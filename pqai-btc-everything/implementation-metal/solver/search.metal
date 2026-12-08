/* search.metal: the solver's kernels for an Apple GPU, for search_metal (metal_shim.h, metal_runtime.mm).
 *
 *   kernel_pool               mode 4, the P2WSH lock: search.cu's kernel_pool
 *   kernel_four_nonce         mode 7, the legacy lock with four components, its nonce component (four.h)
 *   kernel_four_subset_<t>    mode 8, a subset component with t deletions, runs of consecutive ranks (four.h)
 *
 * The job layouts, the round constants and the SHA-256 round come from shared.h and four_job.h, which search.cu shares.
 * The functions below are search.cu's, line for line, with the address spaces that Metal asks for on every pointer:
 * `device` for the job, `thread` for a try's arrays, `constant` for tables of constants; a function that search.cu calls
 * with pointers of both kinds is a template here. __umul64hi is mulhi, __funnelshift_r a rotation, atomicAdd
 * atomic_fetch_add_explicit on a 32-bit counter. The legacy modes 5 and 6 are not here.
 */
#include <metal_stdlib>
using namespace metal;

#define QSB_U32 uint
#define QSB_U64 ulong
#define __device__
#define QSB_G device
#define QSB_P thread
#define QSB_HITS device atomic_uint *
#define QSB_REPORT(cnt, hits, r, v) do {                                                         \
        uint p_ = atomic_fetch_add_explicit((cnt), 1u, memory_order_relaxed);                     \
        if (p_ < MAX_HITS) { (hits)[2 * p_] = (r); (hits)[2 * p_ + 1] = (v); }                    \
    } while (0)

/* a rotation to the right by n, 0 < n < 32 */
#define ROR32(x, n) rotate((uint)(x), (uint)(32 - (n)))

#include "shared.h"

typedef uint u32;
typedef ulong u64;

constant u32 K256[64] = {K256_VALUES};
/* the group order n, and 2^256 - n and 2^256 - p for the folds of mulmod */
constant u64 MN[4] = {0xBFD25E8CD0364141UL, 0xBAAEDCE6AF48A03BUL, 0xFFFFFFFFFFFFFFFEUL, 0xFFFFFFFFFFFFFFFFUL};
constant u64 MP[4] = {0xFFFFFFFEFFFFFC2FUL, 0xFFFFFFFFFFFFFFFFUL, 0xFFFFFFFFFFFFFFFFUL, 0xFFFFFFFFFFFFFFFFUL};
constant u64 CN[3] = {0x402DA1732FC9BEBFUL, 0x4551231950B75FC4UL, 1UL};
constant u64 CP[1] = {0x1000003D1UL};

/* ============================================================ hashes */

/* One SHA-256 compression. `m` is the block as 16 big-endian words. */
static void sha256_compress(thread u32 *s, thread const u32 *m) {
    u32 w[16];
    for (int i = 0; i < 16; i++) w[i] = m[i];
    u32 a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
    for (int i = 0; i < 64; i++) {
        if (i >= 16) SHA_SCHEDULE(w, i);
        SHA_ROUND(K256[i] + w[i & 15]);
    }
    s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
}

/* One compression of a block whose schedule is known in advance: kw[i] = K[i] + W[i]. */
static void sha256_compress_kw(thread u32 *s, device const u32 *kw) {
    u32 a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
    for (int i = 0; i < 64; i++) SHA_ROUND(kw[i]);
    s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
}

static void sha256_init(thread u32 *s) {
    s[0] = 0x6a09e667; s[1] = 0xbb67ae85; s[2] = 0x3c6ef372; s[3] = 0xa54ff53a;
    s[4] = 0x510e527f; s[5] = 0x9b05688c; s[6] = 0x1f83d9ab; s[7] = 0x5be0cd19;
}

/* ============================================================ exact modular arithmetic */

static void mul64(u64 a, u64 b, thread u64 *lo, thread u64 *hi) {
    *lo = a * b;
    *hi = mulhi(a, b);
}

/* x[0..8) := x[0..4) + x[4..8) * c, where c = 2^256 - m has nc limbs. The value modulo m is unchanged. */
static void fold(thread u64 *x, constant u64 *c, int nc) {
    u64 r[8];
    for (int i = 0; i < 8; i++) r[i] = i < 4 ? x[i] : 0;
    for (int i = 0; i < 4; i++) {
        u64 carry = 0;
        for (int j = 0; j < nc; j++) {
            u64 lo, hi;
            mul64(x[4 + i], c[j], &lo, &hi);
            u64 t = r[i + j] + lo;
            u64 c1 = t < lo;
            u64 t2 = t + carry;
            u64 c2 = t2 < carry;
            r[i + j] = t2;
            carry = hi + c1 + c2;
        }
        for (int k = i + nc; k < 8 && carry; k++) {
            u64 t = r[k] + carry;
            carry = t < carry;
            r[k] = t;
        }
    }
    for (int i = 0; i < 8; i++) x[i] = r[i];
}

/* r = a * b mod m, fully reduced. m is the group order n when order is set and the field prime p otherwise. */
template <typename PB>
static void mulmod(thread u64 *r, thread const u64 *a, PB b, int order) {
    u64 p[8];
    for (int i = 0; i < 8; i++) p[i] = 0;
    for (int i = 0; i < 4; i++) {
        u64 carry = 0;
        for (int j = 0; j < 4; j++) {
            u64 lo, hi;
            mul64(a[i], b[j], &lo, &hi);
            u64 t = p[i + j] + lo;
            u64 c1 = t < lo;
            u64 t2 = t + carry;
            u64 c2 = t2 < carry;
            p[i + j] = t2;
            carry = hi + c1 + c2;
        }
        p[i + 4] = carry;
    }
    for (int k = 0; k < 4; k++) {
        if (order) fold(p, CN, 3); else fold(p, CP, 1);
    }
    int ge = 1;
    for (int i = 3; i >= 0; i--) {
        u64 m = order ? MN[i] : MP[i];
        if (p[i] > m) break;
        if (p[i] < m) { ge = 0; break; }
    }
    if (ge) {
        u64 borrow = 0;
        for (int i = 0; i < 4; i++) {
            u64 m = order ? MN[i] : MP[i];
            u64 t = p[i] - m;
            u64 b1 = p[i] < m;
            u64 t2 = t - borrow;
            u64 b2 = t < borrow;
            p[i] = t2;
            borrow = b1 | b2;
        }
    }
    for (int i = 0; i < 4; i++) r[i] = p[i];
}

/* r = a - b mod n, for a and b below n. */
template <typename PA, typename PB>
static void submod_n(thread u64 *r, PA a, PB b) {
    u64 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u64 t = a[i] - b[i];
        u64 b1 = a[i] < b[i];
        u64 t2 = t - borrow;
        u64 b2 = t < borrow;
        r[i] = t2;
        borrow = b1 | b2;
    }
    if (borrow) {
        u64 carry = 0;
        for (int i = 0; i < 4; i++) {
            u64 t = r[i] + MN[i];
            u64 c1 = t < r[i];
            u64 t2 = t + carry;
            u64 c2 = t2 < carry;
            r[i] = t2;
            carry = c1 | c2;
        }
    }
}

template <typename PA, typename PB>
static int le256(PA a, PB b) {
    for (int i = 3; i >= 0; i--) {
        if (a[i] < b[i]) return 1;
        if (a[i] > b[i]) return 0;
    }
    return 1;
}

/* One SHA-256 compression that starts at round `skip`. v: the working variables after the first skip rounds. */
static void sha256_compress_from(thread u32 *out, device const u32 *s, device const u32 *v, int skip, thread const u32 *m) {
    u32 w[16];
    for (int i = 0; i < 16; i++) w[i] = m[i];
    u32 a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], h = v[7];
    for (int i = 0; i < 16; i++)
        if (i >= skip) SHA_ROUND(K256[i] + w[i]);
    for (int i = 16; i < 64; i++) {
        SHA_SCHEDULE(w, i);
        SHA_ROUND(K256[i] + w[i & 15]);
    }
    out[0] = s[0] + a; out[1] = s[1] + b; out[2] = s[2] + c; out[3] = s[3] + d;
    out[4] = s[4] + e; out[5] = s[5] + f; out[6] = s[6] + g; out[7] = s[7] + h;
}

/* A digest reduced below n, from the state of the first SHA-256: the second SHA-256 and one subtraction. */
static void finish_z(thread const u32 *st, thread u64 *z) {
    u32 w[16], zs[8];
    for (int i = 0; i < 8; i++) w[i] = st[i];
    w[8] = 0x80000000;
    for (int i = 9; i < 15; i++) w[i] = 0;
    w[15] = 256;
    sha256_init(zs);
    sha256_compress(zs, w);
    for (int i = 0; i < 4; i++) z[i] = ((u64)zs[6 - 2 * i] << 32) | zs[7 - 2 * i];
    if (le256(MN, z)) {
        u64 borrow = 0;
        for (int i = 0; i < 4; i++) {
            u64 t = z[i] - MN[i];
            u64 b1 = z[i] < MN[i];
            u64 t2 = t - borrow;
            u64 b2 = t < borrow;
            z[i] = t2;
            borrow = b1 | b2;
        }
    }
}

/* search.cu's legacy_finish */
static void legacy_finish(thread const u32 *st, thread u64 *z) { finish_z(st, z); }

/* One digest of a gate (or of a legacy component, at a sequence number), reduced below n: search.cu's gate_digest. */
static void gate_digest(device const DevJob *j, int g, int d, u32 lock, thread u64 *z) {
    u32 st[8], w[32];
    int nb = (int)j->g_blocks[g][d], at = (int)j->g_lock[g][d];
    u32 x = ((lock & 0xff) << 24) | ((lock & 0xff00) << 8) | ((lock >> 8) & 0xff00) | (lock >> 24);
    int wi = at >> 2, sh = 8 * (at & 3);
    for (int i = 0; i < 32; i++) {
        u32 v = i < 16 * nb ? j->g_w[g][d][i] : 0;
        if (i == wi) v |= x >> sh;
        if (sh && i == wi + 1) v |= x << (32 - sh);
        w[i] = v;
    }
    sha256_compress_from(st, j->g_mid[g][d], j->g_pre[g][d], (int)j->g_skip[g][d], w);
    if (nb == 2) sha256_compress(st, w + 16);
    finish_z(st, z);
}

/* T = (r, u), u = min(t, n - t), has the exact length: floor < u <= bound. */
static int length_window(thread const u64 *t, device const u64 *bound, device const u64 *floor_) {
    u64 neg[4];
    const u64 Z[4] = {0, 0, 0, 0};
    submod_n(neg, Z, t);
    int small = le256(t, neg);
    u64 d[4];
    for (int i = 0; i < 4; i++) d[i] = small ? t[i] : neg[i];
    return le256(d, bound) && !le256(d, floor_);
}

/* ============================================================ mode 4: the P2WSH lock */

static int pool_window(device const DevJob *j, int g, thread const u64 *t) {
    return length_window(t, j->g_bound[g], j->g_floor[g]);
}

static int pool_next(thread const u32 *m, thread const u32 *used, thread const u32 *allow, int from, int n) {
    for (int b = from; b < n; b++)
        if (((m[b >> 5] >> (b & 31)) & 1) && ((allow[b >> 5] >> (b & 31)) & 1) && !((used[b >> 5] >> (b & 31)) & 1)) return b;
    return -1;
}

static int pool_in_arm(device const DevJob *j, int o, int arm) {
    if (!j->p_banked) return 1;
    int C = (int)j->p_C, B = (int)j->p_B;
    return o < C || (o >= C + arm * B && o < C + (arm + 1) * B);
}

static int pool_place(device const DevJob *j, thread u32 (*mask)[POOL_WORDS], int arm) {
    int ng = (int)j->g_count, np = (int)j->p_n;
    u32 used[POOL_WORDS] = {0, 0, 0, 0, 0}, allow[POOL_WORDS] = {0, 0, 0, 0, 0};
    for (int o = 0; o < np; o++) if (pool_in_arm(j, o, arm)) allow[o >> 5] |= 1u << (o & 31);
    int choice[GATE_MAX], gi = 0;
    choice[0] = -1;
    while (1) {
        if (choice[gi] >= 0) used[choice[gi] >> 5] &= ~(1u << (choice[gi] & 31));
        int c = pool_next(mask[gi], used, allow, choice[gi] + 1, np);
        if (c < 0) {
            choice[gi] = -1;
            if (gi == 0) return 0;
            gi--;
            continue;
        }
        choice[gi] = c;
        used[c >> 5] |= 1u << (c & 31);
        if (gi == ng - 1) return 1;
        gi++;
        choice[gi] = -1;
    }
}

static int pool_candidate(device const DevJob *j, u64 index) {
    u32 lock = j->g_start + (u32)index;
    int ng = (int)j->g_count, np = (int)j->p_n, arms = j->p_banked ? 2 : 1;
    u32 used[2][POOL_WORDS] = {{0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}};
    int alive = arms == 2 ? 3 : 1;
    u32 mask[GATE_MAX][POOL_WORDS];
    u64 dg[GATE_MAX + 1][4];
    u32 have = 0;
    for (int g = 0; g < ng; g++) {
        u64 x[4], y[4], diff[4], base[4];
        if (j->p_chain) {
            int mx = (int)j->c_x[g], my = (int)j->c_y[g];
            if (!((have >> mx) & 1)) { gate_digest(j, mx / GATE_DIG, mx % GATE_DIG, lock, dg[mx]); have |= 1u << mx; }
            if (!((have >> my) & 1)) { gate_digest(j, my / GATE_DIG, my % GATE_DIG, lock, dg[my]); have |= 1u << my; }
            for (int i = 0; i < 4; i++) { x[i] = dg[mx][i]; y[i] = dg[my][i]; }
        } else {
            gate_digest(j, g, 0, lock, x);
            gate_digest(j, g, 1, lock, y);
        }
        submod_n(diff, y, x);
        if (j->p_shared) {
            if (j->p_half) {
                const u64 Z[4] = {0, 0, 0, 0};
                u64 neg[4];
                submod_n(neg, Z, diff);
                submod_n(base, diff, neg);
            } else mulmod(base, diff, j->p_kinv[0], 1);
            int nt = (int)j->p_ntarg, lo = 0, hi = nt;
            while (lo < hi) {
                int mid = (lo + hi) / 2;
                if (le256(base, j->p_targ[mid])) hi = mid; else lo = mid + 1;
            }
            int near[6] = {lo - 2, lo - 1, lo, lo + 1, 0, nt - 1}, got[2] = {-1, -1};
            for (int c = 0; c < 6; c++) {
                int t_i = near[c];
                if (t_i < 0 || t_i >= nt) continue;
                u64 t[4];
                submod_n(t, base, j->p_targ[t_i]);
                if (!pool_window(j, g, t)) continue;
                int o = (int)j->p_tid[t_i];
                for (int a = 0; a < arms; a++) if (pool_in_arm(j, o, a)) got[a] = o;
            }
            for (int a = 0; a < arms; a++) {
                if (!((alive >> a) & 1)) continue;
                int o = got[a];
                if (o < 0 || ((used[a][o >> 5] >> (o & 31)) & 1)) { alive &= ~(1 << a); continue; }
                used[a][o >> 5] |= 1u << (o & 31);
            }
            if (!alive) return 0;
        } else {
            for (int w = 0; w < POOL_WORDS; w++) mask[g][w] = 0;
            int any = 0;
            for (int o = 0; o < np; o++) {
                u64 t[4], u[4];
                mulmod(base, diff, j->p_kinv[o], 1);
                submod_n(t, base, j->p_s0[o]);
                const u64 Z[4] = {0, 0, 0, 0};
                u64 ns[4];
                submod_n(ns, Z, j->p_s0[o]);
                submod_n(u, base, ns);
                if (pool_window(j, g, t) || pool_window(j, g, u)) { mask[g][o >> 5] |= 1u << (o & 31); any = 1; }
            }
            if (!any) return 0;
        }
    }
    if (j->p_shared) return 1;
    for (int a = 0; a < arms; a++) if (pool_place(j, mask, a)) return 1;
    return 0;
}

/* ============================================================ modes 7 and 8: the legacy lock with four components */

#include "four.h"

/* ============================================================ kernels */

/* What a launch passes besides the job and the hits: the first try, the tries, and for mode 8 the ranks a thread. */
struct LaunchArgs { u64 base; u32 count; u32 run; };

kernel void kernel_pool(device const DevJob *job [[buffer(0)]], constant LaunchArgs &a [[buffer(1)]],
                        device atomic_uint *hit_cnt [[buffer(2)]], device u64 *hits [[buffer(3)]],
                        uint idx [[thread_position_in_grid]]) {
    if (idx >= a.count) return;
    if (pool_candidate(job, a.base + idx)) QSB_REPORT(hit_cnt, hits, a.base + idx, 1);
}

kernel void kernel_four_nonce(device const DevJob *job [[buffer(0)]], constant LaunchArgs &a [[buffer(1)]],
                              device atomic_uint *hit_cnt [[buffer(2)]], device u64 *hits [[buffer(3)]],
                              uint idx [[thread_position_in_grid]]) {
    if (idx >= a.count) return;
    if (four_nonce_try(job, job->g_start + (u32)(a.base + idx))) QSB_REPORT(hit_cnt, hits, a.base + idx, 1);
}

#define FOUR_SUBSET_KERNEL(P)                                                                                 \
    kernel void kernel_four_subset_##P(device const FourSubJob *job [[buffer(0)]], constant LaunchArgs &a [[buffer(1)]], \
                                      device atomic_uint *hit_cnt [[buffer(2)]], device u64 *hits [[buffer(3)]],      \
                                      uint idx [[thread_position_in_grid]]) {                                        \
        four_subset_runs<P>(job, a.base, a.count, a.run, (u64)idx * a.run, hit_cnt, hits);                           \
    }
FOUR_SUBSET_KERNEL(1) FOUR_SUBSET_KERNEL(2) FOUR_SUBSET_KERNEL(3) FOUR_SUBSET_KERNEL(4)
FOUR_SUBSET_KERNEL(5) FOUR_SUBSET_KERNEL(6) FOUR_SUBSET_KERNEL(7) FOUR_SUBSET_KERNEL(8)

/* The layouts as the GPU sees them, in the order of metal_shim.h's lists: the size, then the offset of every field. */
#define OFF(f) (u64)((device const char *)&j->f - (device const char *)j)
kernel void layout_devjob(device const DevJob *j [[buffer(0)]], device u64 *out [[buffer(1)]], uint idx [[thread_position_in_grid]]) {
    if (idx != 0) return;
    out[0] = sizeof(DevJob);
    out[1] = OFF(mode); out[2] = OFF(g_count); out[3] = OFF(g_start); out[4] = OFF(g_floor);
    out[5] = OFF(p_n); out[6] = OFF(p_shared); out[7] = OFF(p_ntarg); out[8] = OFF(p_banked); out[9] = OFF(p_C);
    out[10] = OFF(p_B); out[11] = OFF(p_chain); out[12] = OFF(p_half); out[13] = OFF(p_ndig); out[14] = OFF(c_x);
    out[15] = OFF(c_y); out[16] = OFF(p_kinv); out[17] = OFF(p_s0); out[18] = OFF(p_targ); out[19] = OFF(p_tid);
    out[20] = OFF(g_blocks); out[21] = OFF(g_lock); out[22] = OFF(g_skip); out[23] = OFF(g_mid); out[24] = OFF(g_pre);
    out[25] = OFF(g_w); out[26] = OFF(g_bound);
}
kernel void layout_foursub(device const FourSubJob *j [[buffer(0)]], device u64 *out [[buffer(1)]], uint idx [[thread_position_in_grid]]) {
    if (idx != 0) return;
    out[0] = sizeof(FourSubJob);
    out[1] = OFF(z0); out[2] = OFF(bound); out[3] = OFF(floor_); out[4] = OFF(targ); out[5] = OFF(n_targ);
    out[6] = OFF(n_pos); out[7] = OFF(picks); out[8] = OFF(base_len); out[9] = OFF(cofs); out[10] = OFF(q);
    out[11] = OFF(n_post); out[12] = OFF(pad); out[13] = OFF(pos); out[14] = OFF(mid); out[15] = OFF(mid_at);
    out[16] = OFF(binom); out[17] = OFF(bw); out[18] = OFF(post_kw); out[19] = OFF(full_kw); out[20] = OFF(base);
}
#undef OFF
