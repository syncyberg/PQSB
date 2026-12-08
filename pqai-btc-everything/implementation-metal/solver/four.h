/* four.h: the searches of the legacy lock with four components, modes 7 and 8 (four_job.h). Written once for the
 * Metal kernels (search.metal) and for the CUDA source, which can include it later; today only search_metal runs them.
 *
 * The test is the one of qsb2/legacy_scalars.py, _lookup: d = 2 (z0 - z1) mod n, x = -d mod n, the first key at or
 * above x by binary search, and the two keys around it (with wrap-around); a key k passes when u = k - x mod n has
 * a <= min(u, n - u) <= L, which is floor < min(u, n - u) <= bound. The same keys are checked in the same order, so the
 * hits are exactly Python's.
 *
 * The includer provides what differs between the two languages:
 *   QSB_G, QSB_P     the address spaces of the job and of a thread's arrays (device and thread in Metal; empty in CUDA)
 *   QSB_HITS         the type of the hit counter (a pointer to an atomic counter)
 *   QSB_REPORT(cnt, hits, r, v)  one hit: rank or index r, nonce v
 *   gate_digest, submod_n, le256, length_window, sha256_compress, sha256_compress_kw, legacy_finish: the functions of
 *   search.cu (in Metal, search.metal's copies, whose pointers carry address spaces)
 */
#ifndef QSB_FOUR_H
#define QSB_FOUR_H

#include "four_job.h"

#ifndef QSB_G
#define QSB_G
#define QSB_P
#endif

/* d = 2 (z0 - z1) mod n, for z0 and z1 below n */
__device__ void four_d(QSB_P QSB_U64 d[4], QSB_P const QSB_U64 z0[4], QSB_P const QSB_U64 z1[4]) {
    const QSB_U64 Z[4] = {0, 0, 0, 0};
    QSB_U64 diff[4], neg[4];
    submod_n(diff, z0, z1);
    submod_n(neg, Z, diff);
    submod_n(d, diff, neg);
}

/* The lookup of legacy_scalars._lookup: 1 if a key of the table gives T of exactly the component's length. */
__device__ int four_lookup(QSB_P const QSB_U64 d[4], QSB_G const QSB_U64 *keys, QSB_U32 nk, QSB_G const QSB_U64 *bound,
                           QSB_G const QSB_U64 *floor_) {
    const QSB_U64 Z[4] = {0, 0, 0, 0};
    QSB_U64 x[4], u[4];
    submod_n(x, Z, d);                                   /* x = -d mod n */
    int lo = 0, hi = (int)nk;                            /* bisect_left: the first key at or above x */
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (le256(x, keys + 4 * mid)) hi = mid; else lo = mid + 1;
    }
    int t0 = lo > 0 ? lo - 1 : (int)nk - 1, t1 = lo < (int)nk ? lo : 0;
    submod_n(u, keys + 4 * t0, x);
    if (length_window(u, bound, floor_)) return 1;
    submod_n(u, keys + 4 * t1, x);
    return length_window(u, bound, floor_);
}

/* Mode 7: one sequence number. */
__device__ int four_nonce_try(QSB_G const DevJob *j, QSB_U32 seq) {
    QSB_U64 z1[4], z0[4], d[4];
    gate_digest(j, 0, 0, seq, z1);
    gate_digest(j, 0, 1, seq, z0);
    four_d(d, z0, z1);
    return four_lookup(d, &j->p_targ[0][0], j->p_ntarg, j->g_bound[0], j->g_floor[0]);
}

/* Mode 8: the subset of a rank, in lexicographic order of the positions: c[0] < c[1] < ..., indices into pos. */
template <int P>
__device__ void four_unrank(QSB_G const FourSubJob *j, QSB_U64 r, QSB_P int c[P]) {
    int x = 0, n = (int)j->n_pos;
    for (int i = 0; i < P; i++) {
        int left = P - 1 - i;
        while (1) {
            QSB_U64 b = j->binom[n - 1 - x][left];       /* the subsets that take x here */
            if (r < b) break;
            r -= b;
            x++;
        }
        c[i] = x++;
    }
}

/* Mode 8: `run` consecutive ranks from base + first, as mode 6's kernel_subset_runs. For each deletion k the thread
 * keeps the hash state at the start of the block that holds it (S[k], at message offset sb[k]), hashed with deletions
 * 0 .. k-1 only; the next subset in lexicographic order resumes from the first deletion in which it differs. */
template <int P>
__device__ void four_subset_runs(QSB_G const FourSubJob *j, QSB_U64 base, QSB_U64 count, QSB_U32 run, QSB_U64 first,
                                 QSB_HITS hit_cnt, QSB_G QSB_U64 *hits) {
    if (first >= count) return;
    QSB_U64 last = first + run < count ? first + run : count;
    const int n = (int)j->n_pos;
    const QSB_U32 q = j->q, cofs = j->cofs;
    QSB_U64 z0[4];
    for (int i = 0; i < 4; i++) z0[i] = j->z0[i];
    int c[P];
    four_unrank<P>(j, base + first, c);
    int dm[P];                                           /* message offset of each deletion, in the shortened message */
    for (int k = 0; k < P; k++) dm[k] = (int)(cofs + j->pos[c[k]]) - k * FOUR_PUSH;
    QSB_U32 S[P][8], sb[P];
    for (int x = 0; x < 8; x++) S[0][x] = j->mid[c[0]][x];
    sb[0] = j->mid_at[c[0]];
    int j0 = 0;
    for (QSB_U64 r = first;;) {
        QSB_U32 st[8], w[16];
        for (int x = 0; x < 8; x++) st[x] = S[j0][x];
        QSB_U32 m = sb[j0];
        for (; m < q; m += 64) {
            for (int k = 0; k < P; k++)
                if (k >= j0 && (QSB_U32)dm[k] >= m && (QSB_U32)dm[k] < m + 64) {
                    for (int x = 0; x < 8; x++) S[k][x] = st[x];
                    sb[k] = m;
                }
            if (dm[P - 1] <= (int)m) {                   /* every deletion behind: the shared schedule */
                sha256_compress_kw(st, j->full_kw[m >> 6]);
                continue;
            }
            for (int wi = 0; wi < 16; wi++) {
                int at = (int)m + 4 * wi, nd = 0, split = 0;
                for (int k = 0; k < P; k++) {
                    nd += dm[k] <= at;
                    split |= dm[k] > at && dm[k] < at + 4;
                }
                if (!split) {                            /* no deletion inside this word: one load */
                    QSB_U32 bo = (QSB_U32)(at - (int)cofs + nd * FOUR_PUSH);
                    w[wi] = j->bw[bo & 3][bo >> 2];
                } else {                                 /* a deletion inside it: byte by byte */
                    QSB_U32 v = 0;
                    for (int b = 0; b < 4; b++) {
                        int nb = 0;
                        for (int k = 0; k < P; k++) nb += dm[k] <= at + b;
                        v = (v << 8) | j->base[at + b - (int)cofs + nb * FOUR_PUSH];
                    }
                    w[wi] = v;
                }
            }
            sha256_compress(st, w);
        }
        for (int k = 0; k < P; k++)                      /* a deletion at q or after: its state is the one at q */
            if (k >= j0 && (QSB_U32)dm[k] >= q) {
                for (int x = 0; x < 8; x++) S[k][x] = st[x];
                sb[k] = q;
            }
        for (QSB_U32 o = 0; o < j->n_post / 16; o++) sha256_compress_kw(st, j->post_kw[o]);
        QSB_U64 z1[4], d[4];
        legacy_finish(st, z1);
        four_d(d, z0, z1);
        if (four_lookup(d, &j->targ[0][0], j->n_targ, j->bound, j->floor_)) QSB_REPORT(hit_cnt, hits, base + r, 0);
        if (++r == last) break;
        int i = P - 1;                                   /* the next subset: raise the last position that can rise */
        while (c[i] == n - P + i) i--;
        c[i]++;
        for (int k = 0; k < P; k++)
            if (k > i) c[k] = c[k - 1] + 1;
        for (int k = 0; k < P; k++)
            if (k >= i) dm[k] = (int)(cofs + j->pos[c[k]]) - k * FOUR_PUSH;
        j0 = i;
    }
}

#endif
