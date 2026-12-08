/* search.cu: the signer's searches for the P2WSH lock and the legacy lock with public scalars.
 *
 * Mode 4, the P2WSH lock. A job, written by qsb2/solver.py, holds the h + 1 BIP 143 preimages of one
 * transaction, each cut so that a try hashes only the block with the locktime; the openings' second numbers, sorted
 * with their signs; and for each position its two digests and the bounds of T's exact length. The kernel tries
 * locktimes and reports those at which every position has an opening, each opening used once.
 *
 * Modes 5 and 6, the legacy lock with public scalars, written by qsb2/legacy_solver.py. Both test the short-distance
 * predicate with the public second number s0 of a component: d = 2 (z0 - z1) mod n, and for e = s0 or n - s0 the
 * signature (r, u), u = min(t, n - t) with t = d + e, must have exactly D bytes.
 *   mode 5  the transaction-only component: the nonce is the sequence number, at one locktime. Both legacy digests
 *           change with it; each is cut so that a try hashes only the end of its preimage.
 *   mode 6  a subset component: z0 is fixed for the transaction; z1 hashes the script code with 7 of the 150 dummy
 *           signatures deleted. A try is a subset, by its rank in lexicographic order of the 7 positions in the
 *           script. It hashes from the block before the first deleted push to the end of the preimage; with runs
 *           (--run N, 8 by default) a thread tries N consecutive ranks and hashes each from the block of the first
 *           deletion in which it differs from the rank before. A job may carry several nonces of the transaction
 *           (up to SUB_VAR_MAX): a try then finishes the preimage once for each, from the block where they differ.
 *
 * Modes 7 and 8, the legacy lock with four components, written by qsb2/legacy_four_solver.py. Each component has its
 * own vector of secret scalars. A try computes d = 2 (z0 - z1) mod n and looks it up among the vector's signed scalars
 * e s mod n, sorted, as mode 4 looks up a locktime's digests: only the two neighbours of n - d can give T of exactly D
 * bytes, since the windows of a vector lie apart. A hit names the scalar j and its sign e.
 *   mode 7  component 0: the nonce, as mode 5. z1 is the digest of the whole script, z0 the digest after the first
 *           separator.
 *   mode 8  component 1, 2 or 3: as mode 6, with t of 3 to 5 deletions among the K - G entries of the list that the
 *           earlier components did not take (up to SUB_ENT_MAX).
 *
 * The host checks every report again.
 *
 * GPU build:  nvcc -O3 -o search search.cu
 * CPU build:  g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -pthread -o search_cpu search.cu
 *
 * Both builds run the same kernels. The CPU build is for testing (host_shim.h).
 *
 * Several job files of one mode may be given: they are searched in order in one run, so that the device is set up
 * once. --max-hits and --limit then count over all of them.
 *
 * Output on stdout, one record per line:
 *   JOB <k>                                   several job files: the records that follow are of job k, from 0
 *   HIT b=<locktime>                          mode 4; mode 5 reports the sequence number the same way
 *   HIT r=<rank>                              mode 6: the subset's rank
 *   HIT r=<rank> v=<k>                        mode 6 with several nonces: and which of the job's nonces, from 0
 *   HIT b=<sequence> j=<scalar> e=<sign>      mode 7
 *   HIT r=<rank> j=<scalar> e=<sign>          mode 8
 *   DONE searched=<n> seconds=<s> hits=<k>
 *
 * In the code a position is a gate and the commitments are a pool, the names under which this search was first written.
 * The job format also carries what it needs for two banks of openings and for positions with digests of their own;
 * the P2WSH lock uses neither.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#ifdef QSB_HOST_BUILD
#include "host_shim.h"
#else
#include <cuda_runtime.h>
#define QSB_LAUNCH(kernel, grid, block, ...) kernel<<<grid, block>>>(__VA_ARGS__)
#endif

#define MODE_POOL 4                          /* the job format's number for the P2WSH search */
#define MODE_NONCE 5                         /* the legacy lock: the transaction-only component */
#define MODE_SUBSET 6                        /* the legacy lock: a subset component */
#define MODE_NONCE4 7                        /* the legacy lock with four components: component 0, the nonce */
#define MODE_SUBSET4 8                       /* the legacy lock with four components: a subset component */
#define SUB_ENTRIES 150                      /* mode 6: dummy signatures of a subset component */
#define SUB_PICKS 7                          /* mode 6: of which a spend deletes this many */
#define SUB_ENT_MAX 240                      /* mode 8: list entries a component may choose among */
#define SUB_PICKS_MAX 7                      /* deletions of a try, at most */
#define SUB_KEYS_MAX 128                     /* mode 8: signed scalars of a component's vector */
#define SUB_PUSH 10                          /* bytes of a dummy signature's push: 0x09 and nine bytes */
#define SUB_BASE_MAX 10240                   /* bytes of the script code after the component's first separator */
#define SUB_RUN 8                            /* mode 6: consecutive ranks a thread tries (--run) */
#define SUB_VAR_MAX 8                        /* mode 6: nonces a job may carry, each with its own end of the preimage */
#define SUB_VAR_BLOCKS 4                     /* blocks of post, at most, in which those nonces differ */
#define SUB_FULL_MAX (SUB_BASE_MAX / 64 + 8)  /* message blocks before q */
#define SUB_POST_MAX 4096                    /* 32-bit words of the preimage's end, which every subset shares */
#define POOL_MAX 160                         /* openings of a pool, both banks included */
#define POOL_WORDS 5                         /* 32-bit words of a set of openings */
#define GATE_MAX 10                          /* positions of a job */
#define GATE_DIG 8                           /* digests in one row of the job's tables */
#define MAX_HITS 256
#define MAX_JOB_FILES 256

typedef struct {
    uint32_t mode;
    uint32_t g_count, g_start;
    uint64_t g_floor[GATE_MAX][4];               /* exact lengths: a bound passes only above its floor */
    /* the openings' second numbers and inverse scalars; with one scalar the sorted signed second numbers */
    uint32_t p_n, p_shared, p_ntarg, p_banked, p_C, p_B;   /* two banks: C common openings, then B of bank 0, then B of bank 1 */
    uint32_t p_chain, p_half, p_ndig;            /* shared digests: p_ndig of them, position g takes c_x[g] and c_y[g]; half: k^-1 = 2 */
    uint32_t c_x[GATE_MAX], c_y[GATE_MAX];
    uint64_t p_kinv[POOL_MAX][4], p_s0[POOL_MAX][4];
    uint64_t p_targ[2 * POOL_MAX][4];
    uint32_t p_tid[2 * POOL_MAX];
    uint32_t g_blocks[GATE_MAX][GATE_DIG], g_lock[GATE_MAX][GATE_DIG], g_skip[GATE_MAX][GATE_DIG];
    uint32_t g_mid[GATE_MAX][GATE_DIG][8];       /* the hash state in front of the block that holds the locktime */
    uint32_t g_pre[GATE_MAX][GATE_DIG][8];       /* the working variables after the g_skip rounds of that block that no locktime reaches */
    uint32_t g_w[GATE_MAX][GATE_DIG][32];        /* that block and the one after it, as big-endian words, with the locktime bytes 0 */
    uint64_t g_bound[GATE_MAX][4];
} DevJob;
/* Mode 5 uses DevJob as a job of one position: g_start is the first sequence number, digest 0 of position 0 is z1
 * (after the component's first separator), digest 1 is z0 (after its second), g_bound and g_floor are T's exact
 * length, and p_s0[0], p_s0[1] are s0 and n - s0. Mode 7 the same, with component 0's signed scalars, sorted, in
 * p_targ (p_ntarg of them) and their ids 2 j or 2 j + 1 (e = -1) in p_tid, instead of s0. */

/* Mode 6: one subset component of the legacy lock, for one transaction. The preimage of z1 is
 *     head | script code with 7 dummy-signature pushes deleted | tail
 * where the script code (`base`) is the script after the component's first separator with every separator left out.
 * Every deleted push lies in the run of 150 dummy-signature pushes, so the bytes before the first deleted push are the
 * same for every subset (their hash states are in `mid`), and so are the bytes from message offset `q` on, where all
 * 7 deletions lie behind (they are in `post`, padded, as big-endian words).
 *
 * Two tables the loader derives from those, for speed: `post_kw`, the whole message schedule of each block of `post`
 * with the round constants already added, since those blocks are the same for every subset; and `bw`, the script code
 * as big-endian words starting at every byte offset modulo 4, so that a word of the preimage with no deletion inside
 * it is one load.
 *
 * Mode 8 uses the same job for a component of the lock with four components: `picks` deletions (t, 3 to 5) among
 * `n_ent` pushes (the list entries still free), and the sorted lookup among `keys` in place of s0. Mode 6 has 7 and 150. */
typedef struct {
    uint64_t z0[4];                              /* the component's second digest, below n */
    uint64_t bound[4], floor_[4];                /* T has exactly D bytes: floor < u <= bound */
    uint64_t s0[4], ns0[4];                      /* mode 6: the public second number and n minus it */
    uint32_t n_keys;                             /* mode 8: the signed scalars, sorted, and their ids; 0 in mode 6 */
    uint64_t keys[SUB_KEYS_MAX][4];
    uint32_t kid[SUB_KEYS_MAX];
    uint32_t n_ent, picks;                       /* the pushes a try chooses among, and how many it deletes */
    uint32_t base_len, cofs, q, n_post;          /* cofs: message offset of base[0]; q: where `post` starts */
    uint32_t pos[SUB_ENT_MAX];                   /* offsets in base of the dummy-signature pushes, ascending */
    uint32_t mid[SUB_ENT_MAX][8];                /* the hash state at the block boundary before pos[k] */
    uint32_t mid_at[SUB_ENT_MAX];                /* the message offset of that boundary */
    uint64_t binom[SUB_ENT_MAX + 1][SUB_PICKS_MAX + 1];
    uint8_t base[SUB_BASE_MAX];
    uint32_t post[SUB_POST_MAX];
    alignas(16) uint32_t post_kw[SUB_POST_MAX / 16][64];     /* K[i] + W[i] of each block of post */
    /* Several nonces: the sequence number and the locktime lie in the last blocks of the preimage, so a job may carry
     * n_var nonces of one transaction. Their preimages are the same up to block v_blk of post; each has its own z0
     * and its own v_nblk last blocks. With one nonce, v_blk is the whole of post and v_nblk is 0. */
    uint32_t n_var, v_blk, v_nblk;
    uint64_t z0v[SUB_VAR_MAX][4];
    uint32_t var_post[SUB_VAR_MAX][SUB_VAR_BLOCKS * 16];
    alignas(16) uint32_t var_kw[SUB_VAR_MAX][SUB_VAR_BLOCKS][64];
    uint32_t bw[4][SUB_BASE_MAX / 4 + 1];        /* bw[o][i]: the four bytes of base from 4 i + o, big-endian */
    /* K + W of message block B as it is once all 7 deletions lie before it: from there on the bytes are the same for
     * every subset, at the same message offsets, so a block after a try's last deletion needs no gathering and no
     * schedule. For the blocks before q (post covers the rest). */
    alignas(16) uint32_t full_kw[SUB_FULL_MAX][64];
} SubJob;

/* ============================================================ hashes */

#define K256_VALUES                                                                                \
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, \
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, \
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, \
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, \
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, \
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, \
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, \
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
__device__ __constant__ uint32_t K256[64] = {K256_VALUES};
static const uint32_t K256_HOST[64] = {K256_VALUES};     /* the same constants, for tables the host makes */

#if defined(__CUDA_ARCH__)
#define ROR32(x, n) __funnelshift_r((x), (x), (n))
#else
#define ROR32(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
#endif

/* The round loops are unrolled in full: the message schedule then stays in registers, where a loop with a computed
 * index into it puts it in local memory. On an RTX 5090 this made every legacy mode 1.5 to 1.8 times as fast. */
#ifdef QSB_HOST_BUILD
#define QSB_UNROLL _Pragma("GCC unroll 64")
#else
#define QSB_UNROLL _Pragma("unroll")
#endif

/* One round, with kw = K[i] + W[i]. Uses and updates the working variables a .. h. */
#define SHA_ROUND(kw) do {                                                                       \
        uint32_t t1_ = h + ROR32(e ^ ROR32(e, 5) ^ ROR32(e, 19), 6) + ((e & f) ^ (~e & g)) + (kw);  \
        uint32_t t2_ = ROR32(a ^ ROR32(a, 11) ^ ROR32(a, 20), 2) + ((a & b) ^ (a & c) ^ (b & c));  \
        h = g; g = f; f = e; e = d + t1_; d = c; c = b; b = a; a = t1_ + t2_;                      \
    } while (0)

#ifdef QSB_ARM_SHA
/* The CPU build on 64-bit ARM with the SHA-256 instructions: sha256_compress and sha256_compress_from. */
#include "sha256_armv8.h"
#else
/* The schedule word of round i >= 16, kept in a ring of 16. */
#define SHA_SCHEDULE(w, i) do {                                                                  \
        uint32_t w15_ = w[((i) + 1) & 15], w2_ = w[((i) + 14) & 15];                              \
        w[(i) & 15] += (ROR32(w15_, 7) ^ ROR32(w15_, 18) ^ (w15_ >> 3)) + w[((i) + 9) & 15]        \
                     + (ROR32(w2_, 17) ^ ROR32(w2_, 19) ^ (w2_ >> 10));                           \
    } while (0)

/* One SHA-256 compression. `m` is the block as 16 big-endian words. */
__device__ void sha256_compress(uint32_t s[8], const uint32_t *m) {
    uint32_t w[16];
    QSB_UNROLL
    for (int i = 0; i < 16; i++) w[i] = m[i];
    uint32_t a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
    QSB_UNROLL
    for (int i = 0; i < 64; i++) {
        if (i >= 16) SHA_SCHEDULE(w, i);
        SHA_ROUND(K256[i] + w[i & 15]);
    }
    s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
}
#endif

/* One SHA-256 compression of a block whose schedule is known in advance: kw[i] = K[i] + W[i]. No schedule is
 * computed, and one addition a round is saved. For the blocks that every try of a subset component shares. */
__device__ void sha256_compress_kw(uint32_t s[8], const uint32_t *kw) {
    uint32_t a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
#ifdef QSB_HOST_BUILD
    QSB_UNROLL
    for (int i = 0; i < 64; i++) SHA_ROUND(kw[i]);
#else
    const uint4 *k4 = (const uint4 *)kw;              /* the tables are 16-byte aligned: four words a load */
    QSB_UNROLL
    for (int i = 0; i < 16; i++) {
        uint4 q = __ldg(k4 + i);
        SHA_ROUND(q.x); SHA_ROUND(q.y); SHA_ROUND(q.z); SHA_ROUND(q.w);
    }
#endif
    s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
}

__device__ void sha256_init(uint32_t s[8]) {
    s[0] = 0x6a09e667; s[1] = 0xbb67ae85; s[2] = 0x3c6ef372; s[3] = 0xa54ff53a;
    s[4] = 0x510e527f; s[5] = 0x9b05688c; s[6] = 0x1f83d9ab; s[7] = 0x5be0cd19;
}

/* ============================================================ exact modular arithmetic */

__device__ void mul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
    *lo = a * b;
    *hi = __umul64hi(a, b);
}

/* x[0..8) := x[0..4) + x[4..8) * c, where c = 2^256 - m has nc limbs. The value modulo m is unchanged. */
__device__ void fold(uint64_t x[8], const uint64_t *c, int nc) {
    uint64_t r[8];
    for (int i = 0; i < 8; i++) r[i] = i < 4 ? x[i] : 0;
    for (int i = 0; i < 4; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < nc; j++) {
            uint64_t lo, hi;
            mul64(x[4 + i], c[j], &lo, &hi);
            uint64_t t = r[i + j] + lo;
            uint64_t c1 = t < lo;
            uint64_t t2 = t + carry;
            uint64_t c2 = t2 < carry;
            r[i + j] = t2;
            carry = hi + c1 + c2;
        }
        for (int k = i + nc; k < 8 && carry; k++) {
            uint64_t t = r[k] + carry;
            carry = t < carry;
            r[k] = t;
        }
    }
    for (int i = 0; i < 8; i++) x[i] = r[i];
}

/* r = a * b mod m, fully reduced, for any 256-bit a and b. m is the group order n when order is
 * set and the field prime p otherwise. */
__device__ void mulmod(uint64_t r[4], const uint64_t a[4], const uint64_t b[4], int order) {
    const uint64_t CN[3] = {0x402DA1732FC9BEBFULL, 0x4551231950B75FC4ULL, 1ULL};
    const uint64_t CP[1] = {0x1000003D1ULL};
    const uint64_t MN[4] = {0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};
    const uint64_t MP[4] = {0xFFFFFFFEFFFFFC2FULL, 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL};
    uint64_t p[8];
    for (int i = 0; i < 8; i++) p[i] = 0;
    for (int i = 0; i < 4; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < 4; j++) {
            uint64_t lo, hi;
            mul64(a[i], b[j], &lo, &hi);
            uint64_t t = p[i + j] + lo;
            uint64_t c1 = t < lo;
            uint64_t t2 = t + carry;
            uint64_t c2 = t2 < carry;
            p[i + j] = t2;
            carry = hi + c1 + c2;
        }
        p[i + 4] = carry;
    }
    /* Each fold shrinks the part above 2^256; after four it is gone, for either modulus. */
    for (int k = 0; k < 4; k++) {
        if (order) fold(p, CN, 3); else fold(p, CP, 1);
    }
    int ge = 1;
    for (int i = 3; i >= 0; i--) {
        uint64_t m = order ? MN[i] : MP[i];
        if (p[i] > m) break;
        if (p[i] < m) { ge = 0; break; }
    }
    if (ge) {
        uint64_t borrow = 0;
        for (int i = 0; i < 4; i++) {
            uint64_t m = order ? MN[i] : MP[i];
            uint64_t t = p[i] - m;
            uint64_t b1 = p[i] < m;
            uint64_t t2 = t - borrow;
            uint64_t b2 = t < borrow;
            p[i] = t2;
            borrow = b1 | b2;
        }
    }
    for (int i = 0; i < 4; i++) r[i] = p[i];
}


/* ============================================================ the positions */

/* r = a - b mod n, for a and b below n. */
__device__ void submod_n(uint64_t r[4], const uint64_t a[4], const uint64_t b[4]) {
    const uint64_t MN[4] = {0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};
    uint64_t borrow = 0;
    for (int i = 0; i < 4; i++) {
        uint64_t t = a[i] - b[i];
        uint64_t b1 = a[i] < b[i];
        uint64_t t2 = t - borrow;
        uint64_t b2 = t < borrow;
        r[i] = t2;
        borrow = b1 | b2;
    }
    if (borrow) {
        uint64_t carry = 0;
        for (int i = 0; i < 4; i++) {
            uint64_t t = r[i] + MN[i];
            uint64_t c1 = t < r[i];
            uint64_t t2 = t + carry;
            uint64_t c2 = t2 < carry;
            r[i] = t2;
            carry = c1 | c2;
        }
    }
}

__device__ int le256(const uint64_t a[4], const uint64_t b[4]) {
    for (int i = 3; i >= 0; i--) {
        if (a[i] < b[i]) return 1;
        if (a[i] > b[i]) return 0;
    }
    return 1;
}

#ifndef QSB_ARM_SHA
/* One SHA-256 compression that starts at round `skip`. v: the working variables after the first skip rounds, which
 * the host did once for the job because the first skip words of the block are the same for every candidate. */
__device__ void sha256_compress_from(uint32_t out[8], const uint32_t s[8], const uint32_t v[8], int skip, const uint32_t *m) {
    uint32_t w[16];
    QSB_UNROLL
    for (int i = 0; i < 16; i++) w[i] = m[i];
    uint32_t a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], h = v[7];
    /* skip is below 16 and the same for every thread of a job, so the test is uniform and the loop unrolls */
    QSB_UNROLL
    for (int i = 0; i < 16; i++)
        if (i >= skip) SHA_ROUND(K256[i] + w[i]);
    QSB_UNROLL
    for (int i = 16; i < 64; i++) {
        SHA_SCHEDULE(w, i);
        SHA_ROUND(K256[i] + w[i & 15]);
    }
    out[0] = s[0] + a; out[1] = s[1] + b; out[2] = s[2] + c; out[3] = s[3] + d;
    out[4] = s[4] + e; out[5] = s[5] + f; out[6] = s[6] + g; out[7] = s[7] + h;
}
#endif

/* One digest of a gate for a locktime, reduced below n. d: the digests X of the gate's slots first, then its digest Y.
 * The job holds the block with the locktime as words, and the rounds in front of the locktime's word are done. A
 * digest is below 2^256, which is below 2 n, so one subtraction reduces it. */
__device__ void gate_digest(const DevJob *j, int g, int d, uint32_t lock, uint64_t z[4]) {
    const uint64_t MN[4] = {0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};
    uint32_t st[8], w[32];
    int nb = (int)j->g_blocks[g][d], at = (int)j->g_lock[g][d];
    /* the four bytes, little-endian, at byte `at`: as one big-endian word, then split over the words it touches. Each
     * word is tested against the place, so that w keeps compile-time indices and stays in registers */
    uint32_t x = ((lock & 0xff) << 24) | ((lock & 0xff00) << 8) | ((lock >> 8) & 0xff00) | (lock >> 24);
    int wi = at >> 2, sh = 8 * (at & 3);
    QSB_UNROLL
    for (int i = 0; i < 32; i++) {
        uint32_t v = i < 16 * nb ? j->g_w[g][d][i] : 0;
        if (i == wi) v |= x >> sh;
        if (sh && i == wi + 1) v |= x << (32 - sh);
        w[i] = v;
    }
    sha256_compress_from(st, j->g_mid[g][d], j->g_pre[g][d], (int)j->g_skip[g][d], w);
    if (nb == 2) sha256_compress(st, w + 16);
    for (int i = 0; i < 8; i++) w[i] = st[i];
    w[8] = 0x80000000;
    for (int i = 9; i < 15; i++) w[i] = 0;
    w[15] = 256;
    uint32_t zs[8];
    sha256_init(zs);
    sha256_compress(zs, w);
    for (int i = 0; i < 4; i++) z[i] = ((uint64_t)zs[6 - 2 * i] << 32) | zs[7 - 2 * i];
    if (le256(MN, z)) {
        uint64_t borrow = 0;
        for (int i = 0; i < 4; i++) {
            uint64_t t = z[i] - MN[i];
            uint64_t b1 = z[i] < MN[i];
            uint64_t t2 = t - borrow;
            uint64_t b2 = t < borrow;
            z[i] = t2;
            borrow = b1 | b2;
        }
    }
}


/* A pool job: every gate has one digest X and one digest Y and asks T of exactly its
 * length, a distance of the difference over k within (floor, bound]. With one scalar for the pool, a gate looks up the
 * nearest signed second number, as a table: at most one opening passes, and the try fails when a later gate needs an
 * opening that an earlier gate took. With a scalar for each opening, every opening is tested at every gate, and the try
 * passes when the gates can be given different openings. Gates come in the job's order, the strict ones first. */
/* T = (r, u), u = min(t, n - t), has the exact length: floor < u <= bound. */
__device__ int length_window(const uint64_t t[4], const uint64_t bound[4], const uint64_t floor_[4]) {
    uint64_t neg[4];
    const uint64_t Z[4] = {0, 0, 0, 0};
    submod_n(neg, Z, t);
    int small = le256(t, neg);
    uint64_t d[4];
    for (int i = 0; i < 4; i++) d[i] = small ? t[i] : neg[i];
    return le256(d, bound) && !le256(d, floor_);
}

__device__ int pool_window(const DevJob *j, int g, const uint64_t t[4]) {
    return length_window(t, j->g_bound[g], j->g_floor[g]);
}

__device__ int pool_next(const uint32_t m[POOL_WORDS], const uint32_t used[POOL_WORDS], const uint32_t allow[POOL_WORDS], int from, int n) {
    for (int b = from; b < n; b++)
        if (((m[b >> 5] >> (b & 31)) & 1) && ((allow[b >> 5] >> (b & 31)) & 1) && !((used[b >> 5] >> (b & 31)) & 1)) return b;
    return -1;
}

/* Is opening o in the active pool of an arm: every opening without banks; with banks the common ones and the arm's. */
__device__ int pool_in_arm(const DevJob *j, int o, int arm) {
    if (!j->p_banked) return 1;
    int C = (int)j->p_C, B = (int)j->p_B;
    return o < C || (o >= C + arm * B && o < C + (arm + 1) * B);
}

/* A placement: one opening for each gate, none twice, among the openings an arm allows, by depth-first search. */
__device__ int pool_place(const DevJob *j, uint32_t mask[GATE_MAX][POOL_WORDS], int arm) {
    int ng = (int)j->g_count, np = (int)j->p_n;
    uint32_t used[POOL_WORDS] = {0, 0, 0, 0, 0}, allow[POOL_WORDS] = {0, 0, 0, 0, 0};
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

__device__ int pool_candidate(const DevJob *j, uint64_t index) {
    uint32_t lock = j->g_start + (uint32_t)index;
    int ng = (int)j->g_count, np = (int)j->p_n, arms = j->p_banked ? 2 : 1;
    uint32_t used[2][POOL_WORDS] = {{0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}};
    int alive = arms == 2 ? 3 : 1;                            /* the arms that can still pass, as bits */
    uint32_t mask[GATE_MAX][POOL_WORDS];
    uint64_t dg[GATE_MAX + 1][4];                /* the chain: digest m is made once, when a gate first needs it */
    uint32_t have = 0;
    for (int g = 0; g < ng; g++) {
        uint64_t x[4], y[4], diff[4], base[4];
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
            /* one scalar: at most one opening of an arm passes; a bank-0 opening and its bank-1 partner may both */
            if (j->p_half) {                         /* k = (n + 1) / 2: the difference over k is the difference doubled */
                const uint64_t Z[4] = {0, 0, 0, 0};
                uint64_t neg[4];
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
                uint64_t t[4];
                submod_n(t, base, j->p_targ[t_i]);
                if (!pool_window(j, g, t)) continue;
                int o = (int)j->p_tid[t_i];
                for (int a = 0; a < arms; a++) if (pool_in_arm(j, o, a)) got[a] = o;
            }
            for (int a = 0; a < arms; a++) {
                if (!((alive >> a) & 1)) continue;
                int o = got[a];
                if (o < 0 || ((used[a][o >> 5] >> (o & 31)) & 1)) { alive &= ~(1 << a); continue; }   /* none, or taken */
                used[a][o >> 5] |= 1u << (o & 31);
            }
            if (!alive) return 0;
        } else {
            for (int w = 0; w < POOL_WORDS; w++) mask[g][w] = 0;
            int any = 0;
            for (int o = 0; o < np; o++) {
                uint64_t t[4], u[4];
                mulmod(base, diff, j->p_kinv[o], 1);
                submod_n(t, base, j->p_s0[o]);                     /* e = -1: base - s0 */
                const uint64_t Z[4] = {0, 0, 0, 0};
                uint64_t ns[4];
                submod_n(ns, Z, j->p_s0[o]);
                submod_n(u, base, ns);                             /* e = 1: base + s0 */
                if (pool_window(j, g, t) || pool_window(j, g, u)) { mask[g][o >> 5] |= 1u << (o & 31); any = 1; }
            }
            if (!any) return 0;
        }
    }
    if (j->p_shared) return 1;
    for (int a = 0; a < arms; a++) if (pool_place(j, mask, a)) return 1;
    return 0;
}

__global__ void kernel_pool(const DevJob *job, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= count) return;
    if (pool_candidate(job, base + idx)) {
        uint32_t pos = atomicAdd(hit_cnt, 1);
        if (pos < MAX_HITS) { hits[2 * pos] = base + idx; hits[2 * pos + 1] = 1; }
    }
}

/* ============================================================ the legacy lock */

/* The predicate of a legacy component for its two digests, both below n: d = 2 (z0 - z1), then t = d + e for
 * e = s0 and e = n - s0 (written as d - (n - s0) and d - s0, since submod_n takes values below n). */
__device__ int legacy_pass(const uint64_t z0[4], const uint64_t z1[4], const uint64_t s0[4], const uint64_t ns0[4],
                           const uint64_t bound[4], const uint64_t floor_[4]) {
    const uint64_t Z[4] = {0, 0, 0, 0};
    uint64_t diff[4], neg[4], d[4], t[4];
    submod_n(diff, z0, z1);
    submod_n(neg, Z, diff);
    submod_n(d, diff, neg);                      /* 2 (z0 - z1) */
    submod_n(t, d, ns0);                         /* e = s0 */
    if (length_window(t, bound, floor_)) return 1;
    submod_n(t, d, s0);                          /* e = n - s0 */
    return length_window(t, bound, floor_);
}

/* d = 2 (z0 - z1) mod n, for digests below n. */
__device__ void legacy_double(uint64_t d[4], const uint64_t z0[4], const uint64_t z1[4]) {
    const uint64_t Z[4] = {0, 0, 0, 0};
    uint64_t diff[4], neg[4];
    submod_n(diff, z0, z1);
    submod_n(neg, Z, diff);
    submod_n(d, diff, neg);
}

/* The sorted lookup of modes 7 and 8, as legacy_scalars._lookup: keys are the signed scalars e s mod n, ascending, and
 * x = n - d. Only the keys just below and just above x (wrapping around) can lie within a window of x, since the
 * windows of a vector lie apart; t = key - x must give T of exactly D bytes. Returns the key's id, or -1. */
__device__ int key_lookup(const uint64_t (*keys)[4], const uint32_t *kid, int nk, const uint64_t d[4],
                          const uint64_t bound[4], const uint64_t floor_[4]) {
    const uint64_t Z[4] = {0, 0, 0, 0};
    uint64_t x[4];
    submod_n(x, Z, d);
    int lo = 0, hi = nk;                         /* the first key at or above x */
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (le256(x, keys[mid])) hi = mid; else lo = mid + 1;
    }
    int below = lo == 0 ? nk - 1 : lo - 1, above = lo == nk ? 0 : lo;
    uint64_t t[4];
    submod_n(t, keys[below], x);
    if (length_window(t, bound, floor_)) return (int)kid[below];
    submod_n(t, keys[above], x);
    if (length_window(t, bound, floor_)) return (int)kid[above];
    return -1;
}

/* The second SHA-256 of a legacy digest, from the state of the first: z as a number below n. */
__device__ void legacy_finish(const uint32_t st[8], uint64_t z[4]) {
    const uint64_t MN[4] = {0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};
    uint32_t w[16], zs[8];
    for (int i = 0; i < 8; i++) w[i] = st[i];
    w[8] = 0x80000000;
    for (int i = 9; i < 15; i++) w[i] = 0;
    w[15] = 256;
    sha256_init(zs);
    sha256_compress(zs, w);
    for (int i = 0; i < 4; i++) z[i] = ((uint64_t)zs[6 - 2 * i] << 32) | zs[7 - 2 * i];
    if (le256(MN, z)) {
        uint64_t borrow = 0;
        for (int i = 0; i < 4; i++) {
            uint64_t t = z[i] - MN[i];
            uint64_t b1 = z[i] < MN[i];
            uint64_t t2 = t - borrow;
            uint64_t b2 = t < borrow;
            z[i] = t2;
            borrow = b1 | b2;
        }
    }
}

/* Mode 5: the transaction-only component at one sequence number. gate_digest inserts the sequence number where the
 * P2WSH search inserts the locktime: four bytes, little-endian, at a recorded place in the end of the preimage. */
__global__ void kernel_nonce(const DevJob *j, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= count) return;
    uint32_t seq = j->g_start + (uint32_t)(base + idx);
    uint64_t z1[4], z0[4];
    gate_digest(j, 0, 0, seq, z1);
    gate_digest(j, 0, 1, seq, z0);
    if (legacy_pass(z0, z1, j->p_s0[0], j->p_s0[1], j->g_bound[0], j->g_floor[0])) {
        uint32_t p = atomicAdd(hit_cnt, 1);
        if (p < MAX_HITS) { hits[2 * p] = base + idx; hits[2 * p + 1] = 1; }
    }
}

/* Mode 7: component 0 of the lock with four components at one sequence number, looked up among its scalars. */
__global__ void kernel_nonce4(const DevJob *j, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= count) return;
    uint32_t seq = j->g_start + (uint32_t)(base + idx);
    uint64_t z1[4], z0[4], d[4];
    gate_digest(j, 0, 0, seq, z1);
    gate_digest(j, 0, 1, seq, z0);
    legacy_double(d, z0, z1);
    int m = key_lookup(j->p_targ, j->p_tid, (int)j->p_ntarg, d, j->g_bound[0], j->g_floor[0]);
    if (m >= 0) {
        uint32_t p = atomicAdd(hit_cnt, 1);
        if (p < MAX_HITS) { hits[2 * p] = base + idx; hits[2 * p + 1] = (uint64_t)m; }
    }
}

/* The subset of a rank, in lexicographic order of the positions: c[0] < c[1] < ... < c[P - 1], indices into pos. */
template <int P>
__device__ void subset_unrank(const SubJob *j, uint64_t r, int c[P]) {
    int x = 0, n = (int)j->n_ent;
    for (int i = 0; i < P; i++) {
        int left = P - 1 - i;
        while (1) {
            uint64_t b = j->binom[n - 1 - x][left];             /* the subsets that take x here */
            if (r < b) break;
            r -= b;
            x++;
        }
        c[i] = x++;
    }
}

/* The end of a try of mode 6, from the hash state at q: the blocks of post that every nonce of the job shares, then for
 * each nonce its own last blocks, the second hash and the predicate with its z0. A hit is reported as (rank, nonce). */
__device__ void subset_end(const SubJob *j, const uint32_t at_q[8], uint64_t rank, uint32_t *hit_cnt, uint64_t *hits) {
    uint32_t st[8];
    for (int x = 0; x < 8; x++) st[x] = at_q[x];
    for (uint32_t o = 0; o < j->v_blk; o++) sha256_compress_kw(st, j->post_kw[o]);
    for (uint32_t v = 0; v < j->n_var; v++) {
        uint32_t sv[8];
        for (int x = 0; x < 8; x++) sv[x] = st[x];
        for (uint32_t o = 0; o < j->v_nblk; o++) sha256_compress_kw(sv, j->var_kw[v][o]);
        uint64_t z1[4];
        legacy_finish(sv, z1);
        int m = 0;
        if (j->n_keys) {                                      /* mode 8: the sorted lookup */
            uint64_t d[4];
            legacy_double(d, j->z0v[v], z1);
            m = key_lookup(j->keys, j->kid, (int)j->n_keys, d, j->bound, j->floor_);
        } else if (!legacy_pass(j->z0v[v], z1, j->s0, j->ns0, j->bound, j->floor_)) m = -1;
        if (m >= 0) {
            uint32_t p = atomicAdd(hit_cnt, 1);
            if (p < MAX_HITS) { hits[2 * p] = rank; hits[2 * p + 1] = ((uint64_t)m << 8) | v; }
        }
    }
}

/* Modes 6 and 8: z1 for the subset of rank `rank`, and the predicate. From the hash state before the first deleted push,
 * the blocks up to q are gathered from base, skipping the P deleted pushes; the rest are the shared words of post. */
template <int P>
__device__ void subset_candidate(const SubJob *j, uint64_t rank, uint32_t *hit_cnt, uint64_t *hits) {
    int c[P];
    subset_unrank<P>(j, rank, c);
    uint32_t p[P];
    for (int i = 0; i < P; i++) p[i] = j->pos[c[i]];
    uint32_t st[8], w[16];
    for (int i = 0; i < 8; i++) st[i] = j->mid[c[0]][i];
    uint32_t m = j->mid_at[c[0]], bo = m - j->cofs;
    int k = 0;
    const uint32_t last_del = j->cofs + p[P - 1] - (P - 1) * SUB_PUSH;
    while (m < j->q) {
        if (last_del <= m) {                                  /* all deletions behind: the shared schedule */
            sha256_compress_kw(st, j->full_kw[m >> 6]);
            m += 64;
            continue;
        }
        for (int wi = 0; wi < 16; wi++) {
            while (k < P && bo == p[k]) { bo += SUB_PUSH; k++; }
            if (k == P || p[k] >= bo + 4) {          /* no deletion inside this word: one load */
                w[wi] = j->bw[bo & 3][bo >> 2];
                bo += 4;
                continue;
            }
            uint32_t v = 0;                                   /* a deletion starts inside it: byte by byte */
            for (int b = 0; b < 4; b++) {
                while (k < P && bo == p[k]) { bo += SUB_PUSH; k++; }
                v = (v << 8) | j->base[bo++];
            }
            w[wi] = v;
        }
        sha256_compress(st, w);
        m += 64;
    }
    subset_end(j, st, rank, hit_cnt, hits);
}

template <int P>
__global__ void kernel_subset(const SubJob *job, uint64_t base, uint32_t count, uint32_t *hit_cnt, uint64_t *hits) {
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx >= count) return;
    subset_candidate<P>(job, base + idx, hit_cnt, hits);
}

/* Mode 6 with runs: a thread tries `run` consecutive ranks. Between neighbouring ranks the subsets share their first
 * deletions; the first one that differs moves later in the message, and those after it follow it. The thread keeps,
 * for each deletion k, the hash state at the start of the block that holds it (S[k], at message offset sb[k]), hashed
 * with deletions 0 .. k-1 only. A subset whose first changed deletion is j0 resumes from S[j0], so it hashes from that
 * block on instead of from the block of its first deletion. The digests are those of subset_candidate. */
template <int P>
__global__ void kernel_subset_runs(const SubJob *j, uint64_t base, uint32_t count, uint32_t run, uint32_t *hit_cnt,
                                   uint64_t *hits) {
    uint64_t first = ((uint64_t)blockIdx.x * blockDim.x + threadIdx.x) * run;
    if (first >= count) return;
    uint64_t last = first + run < count ? first + run : count;
    int c[P];
    subset_unrank<P>(j, base + first, c);
    int dm[P];                               /* message offset of each deletion, in the shortened message */
    QSB_UNROLL
    for (int k = 0; k < P; k++) dm[k] = (int)(j->cofs + j->pos[c[k]]) - k * SUB_PUSH;
    uint32_t S[P][8];
    uint32_t sb[P];
    for (int x = 0; x < 8; x++) S[0][x] = j->mid[c[0]][x];
    sb[0] = j->mid_at[c[0]];
    int j0 = 0;
    for (uint64_t r = first;;) {
        uint32_t st[8], w[16];
        for (int x = 0; x < 8; x++) st[x] = S[j0][x];
        uint32_t m = sb[j0];
        for (; m < j->q; m += 64) {
            QSB_UNROLL
            for (int k = 0; k < P; k++)
                if (k >= j0 && (uint32_t)dm[k] >= m && (uint32_t)dm[k] < m + 64) {
                    for (int x = 0; x < 8; x++) S[k][x] = st[x];
                    sb[k] = m;
                }
            if (dm[P - 1] <= (int)m) {                /* all deletions behind: the shared schedule */
                sha256_compress_kw(st, j->full_kw[m >> 6]);
                continue;
            }
            QSB_UNROLL
            for (int wi = 0; wi < 16; wi++) {
                int at = (int)m + 4 * wi, n = 0, split = 0;
                QSB_UNROLL
                for (int k = 0; k < P; k++) {
                    n += dm[k] <= at;
                    split |= dm[k] > at && dm[k] < at + 4;
                }
                if (!split) {                         /* no deletion inside this word: one load */
                    uint32_t bo = (uint32_t)(at - (int)j->cofs + n * SUB_PUSH);
                    w[wi] = j->bw[bo & 3][bo >> 2];
                } else {                              /* a deletion inside it: byte by byte */
                    uint32_t v = 0;
                    for (int b = 0; b < 4; b++) {
                        int nb = 0;
                        QSB_UNROLL
                        for (int k = 0; k < P; k++) nb += dm[k] <= at + b;
                        v = (v << 8) | j->base[at + b - (int)j->cofs + nb * SUB_PUSH];
                    }
                    w[wi] = v;
                }
            }
            sha256_compress(st, w);
        }
        QSB_UNROLL
        for (int k = 0; k < P; k++)           /* a deletion at q or after: its state is the one at q */
            if (k >= j0 && (uint32_t)dm[k] >= j->q) {
                for (int x = 0; x < 8; x++) S[k][x] = st[x];
                sb[k] = j->q;
            }
        subset_end(j, st, base + r, hit_cnt, hits);
        if (++r == last) break;
        /* the next subset in lexicographic order: raise the last position that can rise, and put the ones after it
         * right behind it */
        int i = P - 1;
        while (c[i] == (int)j->n_ent - P + i) i--;
        c[i]++;
        QSB_UNROLL
        for (int k = 0; k < P; k++)
            if (k > i) c[k] = c[k - 1] + 1;
        QSB_UNROLL
        for (int k = 0; k < P; k++)
            if (k >= i) dm[k] = (int)(j->cofs + j->pos[c[k]]) - k * SUB_PUSH;
        j0 = i;
    }
}

/* ============================================================ host: job file */

typedef struct {
    DevJob d;
    uint64_t gate_count;
} Job;

static void die(const char *msg) {
    fprintf(stderr, "search: %s\n", msg);
    exit(2);
}

static void rd(FILE *f, void *p, size_t n) {
    if (fread(p, 1, n, f) != n) die("job file is truncated");
}
static uint32_t rd32(FILE *f) { uint32_t v; rd(f, &v, 4); return v; }
static uint64_t rd64(FILE *f) { uint64_t v; rd(f, &v, 8); return v; }

/* data followed by SHA-256 padding for a message of total_len bytes that ends with data.
 * `before` is the number of message bytes that precede data. */
static uint8_t *pad_message(const uint8_t *data, size_t len, uint64_t total_len, size_t *out_len) {
    size_t padded = len + 1 + 8;
    uint64_t before = total_len - len;
    while ((before + padded) % 64) padded++;
    uint8_t *out = (uint8_t *)calloc(padded, 1);
    memcpy(out, data, len);
    out[len] = 0x80;
    uint64_t bits = total_len * 8;
    for (int i = 0; i < 8; i++) out[padded - 1 - i] = (uint8_t)(bits >> (8 * i));
    *out_len = padded;
    return out;
}

/* One digest of a gate job: the hash state, the end of the preimage with the locktime, as gate_digest reads it. */
static void read_digest(FILE *f, DevJob *d, uint32_t g, uint32_t k) {
    rd(f, d->g_mid[g][k], 32);
    uint64_t total = rd64(f);
    uint32_t suffix_len = rd32(f);
    d->g_lock[g][k] = rd32(f);
    rd(f, d->g_pre[g][k], 32);
    uint8_t suffix[128];
    if (suffix_len > 128 || d->g_lock[g][k] + 4 > suffix_len || d->g_lock[g][k] >= 64 || (total - suffix_len) % 64) die("gate: bad digest suffix");
    rd(f, suffix, suffix_len);
    for (int i = 0; i < 4; i++) suffix[d->g_lock[g][k] + i] = 0;
    size_t padded;
    uint8_t *p = pad_message(suffix, suffix_len, total, &padded);
    if (padded > 128) die("gate: digest suffix too long once padded");
    for (size_t i = 0; i < padded / 4; i++)
        d->g_w[g][k][i] = ((uint32_t)p[4 * i] << 24) | ((uint32_t)p[4 * i + 1] << 16) | ((uint32_t)p[4 * i + 2] << 8) | p[4 * i + 3];
    d->g_blocks[g][k] = (uint32_t)(padded / 64);
    d->g_skip[g][k] = d->g_lock[g][k] / 4;
    free(p);

}

static void load_job(const char *path, Job *job) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open the job file");
    memset(job, 0, sizeof *job);
    DevJob *d = &job->d;
    char magic[8];
    rd(f, magic, 8);
    if (memcmp(magic, "QSBJOB3", 8) != 0) die("not a job file of this version");
    d->mode = rd32(f);
    if (d->mode == MODE_NONCE) {                 /* the legacy lock's transaction-only component */
        d->g_count = 1;
        d->g_start = rd32(f);
        job->gate_count = rd64(f);
        if (job->gate_count == 0 || (uint64_t)d->g_start + job->gate_count > 0x100000000ULL) die("nonce: bad range of sequence numbers");
        rd(f, d->g_bound[0], 32); rd(f, d->g_floor[0], 32);
        rd(f, d->p_s0[0], 32); rd(f, d->p_s0[1], 32);
        read_digest(f, d, 0, 0);                 /* z1 */
        read_digest(f, d, 0, 1);                 /* z0 */
        fclose(f);
        return;
    }
    if (d->mode == MODE_NONCE4) {                /* the lock with four components: component 0 */
        d->g_count = 1;
        d->g_start = rd32(f);
        job->gate_count = rd64(f);
        if (job->gate_count == 0 || (uint64_t)d->g_start + job->gate_count > 0x100000000ULL) die("nonce: bad range of sequence numbers");
        rd(f, d->g_bound[0], 32); rd(f, d->g_floor[0], 32);
        d->p_ntarg = rd32(f);
        if (d->p_ntarg < 2 || d->p_ntarg > 2 * POOL_MAX) die("nonce: bad number of scalars");
        for (uint32_t t = 0; t < d->p_ntarg; t++) { rd(f, d->p_targ[t], 32); d->p_tid[t] = rd32(f); }
        read_digest(f, d, 0, 0);                 /* z1, the whole script */
        read_digest(f, d, 0, 1);                 /* z0, after the first separator */
        fclose(f);
        return;
    }
    if (d->mode != MODE_POOL) die("not a job of mode 4, 5 or 7");
    uint8_t unused[12 + 200];                    /* three words and 200 bytes that the job format keeps for other searches */
    rd(f, unused, sizeof unused);
    d->g_count = rd32(f); d->g_start = rd32(f);
    job->gate_count = rd64(f);
    if (d->g_count < 1 || d->g_count > GATE_MAX || job->gate_count == 0 || job->gate_count > 0x100000000ULL) die("gate: bad number of gates or range");
    d->p_n = rd32(f);
    uint32_t pflags = rd32(f);                   /* bit 0: one scalar; bit 1: two banks, C and B follow; bit 2: shared digests;
                                                  * bit 3: the scalar (n + 1) / 2, a doubling for the division */
    d->p_shared = pflags & 1; d->p_banked = (pflags >> 1) & 1; d->p_chain = (pflags >> 2) & 1; d->p_half = (pflags >> 3) & 1;
    if (d->p_half && !d->p_shared) die("pool: the scalar (n + 1) / 2 is one scalar for the pool");
    if (d->p_banked) {
        d->p_C = rd32(f); d->p_B = rd32(f);
        if (d->p_C + 2 * d->p_B != d->p_n || d->p_C + d->p_B < d->g_count) die("pool: bad banks");
    }
    if (d->p_n < 1 || d->p_n > POOL_MAX || d->p_n < d->g_count) die("pool: bad size");
    for (uint32_t o = 0; o < d->p_n; o++) rd(f, d->p_s0[o], 32);
    for (uint32_t o = 0; o < (d->p_shared ? 1 : d->p_n); o++) rd(f, d->p_kinv[o], 32);
    if (d->p_shared) {
        d->p_ntarg = rd32(f);
        if (d->p_ntarg != 2 * d->p_n) die("pool: two signed second numbers an opening");
        for (uint32_t t = 0; t < d->p_ntarg; t++) { rd(f, d->p_targ[t], 32); d->p_tid[t] = rd32(f); if (d->p_tid[t] >= d->p_n) die("pool: bad opening"); }
    }
    if (d->p_chain) {                            /* shared digests: each position's bound, floor and two digests by number, then the digests */
        d->p_ndig = rd32(f);
        if (d->p_ndig < 2 || d->p_ndig > d->g_count + 1 || d->p_ndig > 32) die("pool: bad number of digests of the chain");
        for (uint32_t g = 0; g < d->g_count; g++) {
            rd(f, d->g_bound[g], 32); rd(f, d->g_floor[g], 32);
            d->c_x[g] = rd32(f); d->c_y[g] = rd32(f);
            if (d->c_x[g] >= d->p_ndig || d->c_y[g] >= d->p_ndig) die("pool: a gate's digest out of range");
        }
        for (uint32_t m = 0; m < d->p_ndig; m++) read_digest(f, d, m / GATE_DIG, m % GATE_DIG);
    } else {
        for (uint32_t g = 0; g < d->g_count; g++) {    /* digests of its own: its bound and floor, one digest X and one Y */
            rd(f, d->g_bound[g], 32); rd(f, d->g_floor[g], 32);
            for (uint32_t k = 0; k < 2; k++) read_digest(f, d, g, k);
        }
    }
    fclose(f);
}

/* ============================================================ host: main */

static double now_s() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec / 1e9;
}

static void check(cudaError_t e, const char *what) {
    if (e != cudaSuccess) {
        fprintf(stderr, "search: %s: %s\n", what, cudaGetErrorString(e));
        exit(3);
    }
}

static int cmp_hit(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

/* ============================================================ host: the legacy lock's subset search */

static uint32_t peek_mode(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open the job file");
    char magic[8];
    rd(f, magic, 8);
    if (memcmp(magic, "QSBJOB3", 8) != 0) die("not a job file of this version");
    uint32_t mode = rd32(f);
    fclose(f);
    return mode;
}

/* The whole message schedule of a block, with the round constants added. */
static void block_kw(const uint32_t *m, uint32_t kw[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = m[i];
    for (int i = 16; i < 64; i++) {
        uint32_t w15 = w[i - 15], w2 = w[i - 2];
        w[i] = w[i - 16] + (ROR32(w15, 7) ^ ROR32(w15, 18) ^ (w15 >> 3)) + w[i - 7] + (ROR32(w2, 17) ^ ROR32(w2, 19) ^ (w2 >> 10));
    }
    for (int i = 0; i < 64; i++) kw[i] = K256_HOST[i] + w[i];
}

/* A mode-6 job: the ranks to try, then the component's numbers, its script code and offsets, the hash states before
 * each dummy-signature push, and the shared end of the preimage. Every offset is checked against the others. */
static void load_subset(const char *path, SubJob *s, uint64_t *start, uint64_t *count) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open the job file");
    memset(s, 0, sizeof *s);
    char magic[8];
    rd(f, magic, 8);
    if (memcmp(magic, "QSBJOB3", 8) != 0) die("not a job file of this version");
    uint32_t mode = rd32(f);
    if (mode != MODE_SUBSET && mode != MODE_SUBSET4) die("subset: not a job of mode 6 or 8");
    *start = rd64(f); *count = rd64(f);
    rd(f, s->z0, 32); rd(f, s->bound, 32); rd(f, s->floor_, 32);
    if (mode == MODE_SUBSET) { rd(f, s->s0, 32); rd(f, s->ns0, 32); }
    else {                                       /* mode 8: the vector's signed scalars, ascending, and their ids */
        s->n_keys = rd32(f);
        if (s->n_keys < 2 || s->n_keys > SUB_KEYS_MAX) die("subset: bad number of scalars");
        for (uint32_t t = 0; t < s->n_keys; t++) { rd(f, s->keys[t], 32); s->kid[t] = rd32(f); }
    }
    s->cofs = rd32(f); s->q = rd32(f); s->base_len = rd32(f);
    if (s->base_len > SUB_BASE_MAX) die("subset: script code too long");
    rd(f, s->base, s->base_len);
    s->n_ent = rd32(f);
    if (mode == MODE_SUBSET) {
        if (s->n_ent != SUB_ENTRIES) die("subset: not 150 dummy signatures");
        s->picks = SUB_PICKS;
    } else {
        s->picks = rd32(f);
        if (s->picks < 3 || s->picks > 5 || s->n_ent < s->picks || s->n_ent > SUB_ENT_MAX) die("subset: bad list or number of deletions");
    }
    const uint32_t n_ent = s->n_ent, picks = s->picks;
    for (uint32_t k = 0; k < n_ent; k++) {
        s->pos[k] = rd32(f);
        if ((k && s->pos[k] < s->pos[k - 1] + SUB_PUSH) || s->pos[k] + SUB_PUSH > s->base_len) die("subset: bad offset of a push");
    }
    for (uint32_t k = 0; k < n_ent; k++) {
        rd(f, s->mid[k], 32);
        s->mid_at[k] = rd32(f);
        if (s->mid_at[k] % 64 || s->mid_at[k] < s->cofs || s->mid_at[k] > s->cofs + s->pos[k]) die("subset: bad hash state");
    }
    s->n_post = rd32(f);
    if (s->n_post % 16 || s->n_post > SUB_POST_MAX) die("subset: bad end of the preimage");
    rd(f, s->post, 4 * (size_t)s->n_post);
    s->n_var = rd32(f);                          /* the nonces: 1, or several with their own z0 and last blocks */
    if (s->n_var < 1 || s->n_var > SUB_VAR_MAX) die("subset: bad number of nonces");
    memcpy(s->z0v[0], s->z0, 32);
    s->v_blk = s->n_post / 16;
    if (s->n_var > 1) {
        s->v_blk = rd32(f);
        if (s->v_blk > s->n_post / 16 || s->n_post / 16 - s->v_blk > SUB_VAR_BLOCKS) die("subset: bad blocks of the nonces");
    }
    s->v_nblk = s->n_post / 16 - s->v_blk;
    memcpy(s->var_post[0], s->post + 16 * s->v_blk, 64 * (size_t)s->v_nblk);
    for (uint32_t v = 1; v < s->n_var; v++) {
        rd(f, s->z0v[v], 32);
        rd(f, s->var_post[v], 64 * (size_t)s->v_nblk);
    }
    fclose(f);
    /* every deletion lies before q, and the gathered bytes stay inside the script code */
    if (s->q % 64 || s->q + picks * SUB_PUSH < s->cofs + s->pos[n_ent - 1] + SUB_PUSH
        || s->q - s->cofs + picks * SUB_PUSH > s->base_len) die("subset: bad start of the shared end");
    for (uint32_t m = 0; m <= n_ent; m++)
        for (uint32_t k = 0; k <= picks; k++)
            s->binom[m][k] = k == 0 ? 1 : m == 0 ? 0 : s->binom[m - 1][k - 1] + s->binom[m - 1][k];
    /* the shared blocks' schedules, with the round constants added */
    for (uint32_t blk = 0; blk < s->n_post / 16; blk++) block_kw(s->post + 16 * blk, s->post_kw[blk]);
    for (uint32_t v = 0; v < s->n_var; v++)
        for (uint32_t blk = 0; blk < s->v_nblk; blk++) block_kw(s->var_post[v] + 16 * blk, s->var_kw[v][blk]);
    /* the script code as big-endian words from every byte offset; bytes past its end read as zero */
    for (int o = 0; o < 4; o++)
        for (uint32_t i = 0; i <= SUB_BASE_MAX / 4; i++) {
            uint32_t v = 0;
            for (int b = 0; b < 4; b++) {
                uint32_t at = 4 * i + o + b;
                v = (v << 8) | (at < s->base_len ? s->base[at] : 0);
            }
            s->bw[o][i] = v;
        }
    if (s->q / 64 > SUB_FULL_MAX) die("subset: preimage too long");
    for (uint32_t blk = 0; blk < s->q / 64; blk++) {
        if (64 * blk < s->cofs) continue;                      /* no deletion lies before such a block */
        uint32_t at = 64 * blk - s->cofs + picks * SUB_PUSH, m[16];
        for (int i = 0; i < 16; i++) m[i] = s->bw[at & 3][(at >> 2) + i];
        block_kw(m, s->full_kw[blk]);
    }
    if (*count == 0 || *start + *count > s->binom[n_ent][picks]) die("subset: bad range of ranks");
}

/* A launch of the subset kernel for the job's number of deletions, with runs or without. */
#define SUBSET_LAUNCH(P) do {                                                                                          \
        if (run > 1) {                                                                                                 \
            uint32_t threads = (n + run - 1) / run;                                                                    \
            QSB_LAUNCH(kernel_subset_runs<P>, (threads + 127) / 128, 128, d_job, base, n, run, d_hit_cnt, d_hits);     \
        } else {                                                                                                       \
            QSB_LAUNCH(kernel_subset<P>, (n + 255) / 256, 256, d_job, base, n, d_hit_cnt, d_hits);                     \
        }                                                                                                              \
    } while (0)

static void launch_subset(uint32_t picks, const SubJob *d_job, uint64_t base, uint32_t n, uint32_t run,
                          uint32_t *d_hit_cnt, uint64_t *d_hits) {
    switch (picks) {
    case 3: SUBSET_LAUNCH(3); break;
    case 4: SUBSET_LAUNCH(4); break;
    case 5: SUBSET_LAUNCH(5); break;
    case 7: SUBSET_LAUNCH(7); break;
    default: die("subset: no kernel for this number of deletions");
    }
}

static int run_subset(const char **paths, int n_jobs, uint64_t from, uint64_t limit, int max_hits, uint32_t batch,
                      uint32_t run) {
    SubJob *h = (SubJob *)calloc(1, sizeof(SubJob));
    if (!h) die("out of memory");
    uint64_t start, count;
    int job_i = 0;
    load_subset(paths[0], h, &start, &count);
    SubJob *d_job;
    uint32_t *d_hit_cnt;
    uint64_t *d_hits;
    check(cudaMalloc((void **)&d_job, sizeof(SubJob)), "allocate");
    check(cudaMalloc((void **)&d_hit_cnt, 4), "allocate");
    check(cudaMalloc((void **)&d_hits, MAX_HITS * 16), "allocate");
    check(cudaMemcpy(d_job, h, sizeof(SubJob), cudaMemcpyHostToDevice), "copy");
    check(cudaDeviceSetLimit(cudaLimitStackSize, 16384), "set stack size");
    uint64_t pos = from, searched = 0;
    int hits_out = 0, done = 0;
    double t0 = now_s(), last = t0;
    if (pos >= count) die("the start is past the end of the search space");
#ifdef QSB_HOST_BUILD
    fprintf(stderr, "search, a subset component, CPU build\n");
#else
    fprintf(stderr, "search, a subset component, GPU build\n");
#endif
    if (n_jobs > 1) printf("JOB 0\n");
    while (!done) {
        uint64_t left = count - pos;
        uint32_t n = left < batch ? (uint32_t)left : batch;
        if (limit && searched + n > limit) n = (uint32_t)(limit - searched);
        uint32_t zero = 0;
        check(cudaMemcpy(d_hit_cnt, &zero, 4, cudaMemcpyHostToDevice), "copy");
        launch_subset(h->picks, d_job, start + pos, n, run, d_hit_cnt, d_hits);
        check(cudaDeviceSynchronize(), "subset kernel");
        check(cudaGetLastError(), "subset kernel");
        searched += n;
        uint32_t n_hits;
        check(cudaMemcpy(&n_hits, d_hit_cnt, 4, cudaMemcpyDeviceToHost), "copy");
        if (n_hits > MAX_HITS) n_hits = MAX_HITS;
        if (n_hits) {
            uint64_t found[MAX_HITS * 2];
            check(cudaMemcpy(found, d_hits, (size_t)n_hits * 16, cudaMemcpyDeviceToHost), "copy");
            qsort(found, n_hits, 16, cmp_hit);
            for (uint32_t i = 0; i < n_hits && hits_out < max_hits; i++, hits_out++) {
                unsigned long long r = (unsigned long long)found[2 * i], v = found[2 * i + 1] & 0xff;
                uint32_t m = (uint32_t)(found[2 * i + 1] >> 8);
                printf("HIT r=%llu", r);
                if (h->n_keys) printf(" j=%u e=%d", m >> 1, (m & 1) ? -1 : 1);
                if (h->n_var > 1) printf(" v=%llu", v);
                printf("\n");
            }
            fflush(stdout);
        }
        pos += n;
        if (pos >= count) done = 1;
        if (hits_out >= max_hits || (limit && searched >= limit)) done = 1;
        else if (done && job_i + 1 < n_jobs) {
            load_subset(paths[++job_i], h, &start, &count);
            check(cudaMemcpy(d_job, h, sizeof(SubJob), cudaMemcpyHostToDevice), "copy");
            pos = 0;
            printf("JOB %d\n", job_i);
            done = 0;
        }
        double t = now_s();
        if (t - last > 5 || done) {
            fprintf(stderr, "searched %.1f M at %.2f M/s\n", searched / 1e6, searched / 1e6 / (t - t0 + 1e-9));
            last = t;
        }
    }
    printf("DONE searched=%llu seconds=%.2f hits=%d\n", (unsigned long long)searched, now_s() - t0, hits_out);
    free(h);
    return 0;
}

int main(int argc, char **argv) {
    const char *job_paths[MAX_JOB_FILES];
    int n_jobs = 0, job_i = 0;
    uint64_t from = 0, limit = 0;
    int max_hits = 1, device = 0, threads = 1;
    uint32_t batch = 1 << 20, run = SUB_RUN;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        const char *v = i + 1 < argc ? argv[i + 1] : NULL;
        if (!strcmp(a, "--from") && v) { from = strtoull(v, 0, 0); i++; }
        else if (!strcmp(a, "--limit") && v) { limit = strtoull(v, 0, 0); i++; }
        else if (!strcmp(a, "--max-hits") && v) { max_hits = atoi(v); i++; }
        else if (!strcmp(a, "--device") && v) { device = atoi(v); i++; }
        else if (!strcmp(a, "--threads") && v) { threads = atoi(v); i++; }
        else if (!strcmp(a, "--batch") && v) { batch = (uint32_t)strtoul(v, 0, 0); i++; }
        else if (!strcmp(a, "--run") && v) { run = (uint32_t)strtoul(v, 0, 0); i++; }
        else if (a[0] != '-' && n_jobs < MAX_JOB_FILES) job_paths[n_jobs++] = a;
        else die("usage: search JOB [JOB ...] [--from N] [--limit N] [--max-hits N] [--batch N] [--run N] [--device N] [--threads N]");
    }
    if (!n_jobs) die("no job file");
    if (batch == 0 || run == 0 || max_hits < 1 || threads < 1) die("bad --batch, --run, --max-hits or --threads");
#ifdef QSB_HOST_BUILD
    qsb_host_threads = threads;
#else
    (void)threads;
#endif
    check(cudaSetDevice(device), "select device");
    uint32_t mode0 = peek_mode(job_paths[0]);
    if (mode0 == MODE_SUBSET || mode0 == MODE_SUBSET4) return run_subset(job_paths, n_jobs, from, limit, max_hits, batch, run);

    Job job;
    load_job(job_paths[0], &job);
    const DevJob *h = &job.d;

    DevJob *d_job;
    uint32_t *d_hit_cnt;
    uint64_t *d_hits;
    check(cudaMalloc((void **)&d_job, sizeof(DevJob)), "allocate");
    check(cudaMalloc((void **)&d_hit_cnt, 4), "allocate");
    check(cudaMalloc((void **)&d_hits, MAX_HITS * 16), "allocate");
    check(cudaMemcpy(d_job, h, sizeof(DevJob), cudaMemcpyHostToDevice), "copy");
    check(cudaDeviceSetLimit(cudaLimitStackSize, 16384), "set stack size");

    uint64_t inner_end = job.gate_count, pos = from, searched = 0;
    int hits_out = 0, done = 0;
    double start = now_s(), last = start;
    if (pos >= inner_end) die("the start is past the end of the search space");
#ifdef QSB_HOST_BUILD
    const char *build = "CPU build";
#else
    const char *build = "GPU build";
#endif
    fprintf(stderr, "search, %u positions, %s\n", h->g_count, build);
    if (n_jobs > 1) printf("JOB 0\n");

    while (!done) {
        uint64_t left = inner_end - pos;
        uint32_t count = left < batch ? (uint32_t)left : batch;
        if (limit && searched + count > limit) count = (uint32_t)(limit - searched);
        uint32_t zero = 0;
        check(cudaMemcpy(d_hit_cnt, &zero, 4, cudaMemcpyHostToDevice), "copy");
        if (h->mode == MODE_NONCE) QSB_LAUNCH(kernel_nonce, (count + 255) / 256, 256, d_job, pos, count, d_hit_cnt, d_hits);
        else if (h->mode == MODE_NONCE4) QSB_LAUNCH(kernel_nonce4, (count + 255) / 256, 256, d_job, pos, count, d_hit_cnt, d_hits);
        else QSB_LAUNCH(kernel_pool, (count + 255) / 256, 256, d_job, pos, count, d_hit_cnt, d_hits);
        check(cudaDeviceSynchronize(), "search kernel");
        check(cudaGetLastError(), "search kernel");
        searched += count;

        uint32_t n_hits;
        check(cudaMemcpy(&n_hits, d_hit_cnt, 4, cudaMemcpyDeviceToHost), "copy");
        if (n_hits > MAX_HITS) n_hits = MAX_HITS;
        if (n_hits) {
            uint64_t found[MAX_HITS * 2];
            check(cudaMemcpy(found, d_hits, (size_t)n_hits * 16, cudaMemcpyDeviceToHost), "copy");
            qsort(found, n_hits, 16, cmp_hit);
            for (uint32_t i = 0; i < n_hits && hits_out < max_hits; i++, hits_out++)
                if (h->mode == MODE_NONCE4)
                    printf("HIT b=%u j=%u e=%d\n", h->g_start + (uint32_t)found[2 * i], (uint32_t)(found[2 * i + 1] >> 1),
                           (found[2 * i + 1] & 1) ? -1 : 1);
                else printf("HIT b=%u\n", h->g_start + (uint32_t)found[2 * i]);
            fflush(stdout);
        }

        pos += count;
        if (pos >= inner_end) done = 1;
        if (hits_out >= max_hits || (limit && searched >= limit)) done = 1;
        else if (done && job_i + 1 < n_jobs) {       /* the next job, on the device as it is set up */
            uint32_t was = h->mode;
            load_job(job_paths[++job_i], &job);
            if (h->mode != was) die("several job files must be of one mode");
            check(cudaMemcpy(d_job, h, sizeof(DevJob), cudaMemcpyHostToDevice), "copy");
            inner_end = job.gate_count;
            pos = 0;
            printf("JOB %d\n", job_i);
            done = 0;
        }
        double t = now_s();
        if (t - last > 5 || done) {
            fprintf(stderr, "searched %.1f M at %.2f M/s\n", searched / 1e6, searched / 1e6 / (t - start + 1e-9));
            last = t;
        }
    }
    printf("DONE searched=%llu seconds=%.2f hits=%d\n", (unsigned long long)searched, now_s() - start, hits_out);
    return 0;
}
