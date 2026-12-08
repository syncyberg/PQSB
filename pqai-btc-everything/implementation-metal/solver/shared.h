/* shared.h: what the CUDA source (search.cu) and the Metal kernels (search.metal) share: the sizes and layout of a job
 * of mode 4 (and of mode 7, which uses the same layout), the SHA-256 round constants, and one round and one schedule
 * step of SHA-256 as macros. Plain C, with the integer types as macros: Metal names them uint and ulong.
 * The includer defines ROR32(x, n), a rotation to the right, before a round is used. */
#ifndef QSB_SHARED_H
#define QSB_SHARED_H

#ifndef QSB_U32
#define QSB_U32 uint32_t
#define QSB_U64 uint64_t
#endif

#define POOL_MAX 160                         /* openings of a pool, both banks included */
#define POOL_WORDS 5                         /* 32-bit words of a set of openings */
#define GATE_MAX 10                          /* positions of a job */
#define GATE_DIG 8                           /* digests in one row of the job's tables */
#define MAX_HITS 256

typedef struct {
    QSB_U32 mode;
    QSB_U32 g_count, g_start;
    QSB_U64 g_floor[GATE_MAX][4];               /* exact lengths: a bound passes only above its floor */
    /* the openings' second numbers and inverse scalars; with one scalar the sorted signed second numbers */
    QSB_U32 p_n, p_shared, p_ntarg, p_banked, p_C, p_B;   /* two banks: C common openings, then B of bank 0, then B of bank 1 */
    QSB_U32 p_chain, p_half, p_ndig;            /* shared digests: p_ndig of them, position g takes c_x[g] and c_y[g]; half: k^-1 = 2 */
    QSB_U32 c_x[GATE_MAX], c_y[GATE_MAX];
    QSB_U64 p_kinv[POOL_MAX][4], p_s0[POOL_MAX][4];
    QSB_U64 p_targ[2 * POOL_MAX][4];
    QSB_U32 p_tid[2 * POOL_MAX];
    QSB_U32 g_blocks[GATE_MAX][GATE_DIG], g_lock[GATE_MAX][GATE_DIG], g_skip[GATE_MAX][GATE_DIG];
    QSB_U32 g_mid[GATE_MAX][GATE_DIG][8];       /* the hash state in front of the block that holds the locktime */
    QSB_U32 g_pre[GATE_MAX][GATE_DIG][8];       /* the working variables after the g_skip rounds of that block that no locktime reaches */
    QSB_U32 g_w[GATE_MAX][GATE_DIG][32];        /* that block and the one after it, as big-endian words, with the locktime bytes 0 */
    QSB_U64 g_bound[GATE_MAX][4];
} DevJob;

#define K256_VALUES                                                                                \
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, \
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, \
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, \
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, \
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, \
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, \
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, \
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2

/* One round, with kw = K[i] + W[i]. Uses and updates the working variables a .. h. */
#define SHA_ROUND(kw) do {                                                                       \
        uint32_t t1_ = h + ROR32(e ^ ROR32(e, 5) ^ ROR32(e, 19), 6) + ((e & f) ^ (~e & g)) + (kw);  \
        uint32_t t2_ = ROR32(a ^ ROR32(a, 11) ^ ROR32(a, 20), 2) + ((a & b) ^ (a & c) ^ (b & c));  \
        h = g; g = f; f = e; e = d + t1_; d = c; c = b; b = a; a = t1_ + t2_;                      \
    } while (0)

/* The schedule word of round i >= 16, kept in a ring of 16. */
#define SHA_SCHEDULE(w, i) do {                                                                  \
        uint32_t w15_ = w[((i) + 1) & 15], w2_ = w[((i) + 14) & 15];                              \
        w[(i) & 15] += (ROR32(w15_, 7) ^ ROR32(w15_, 18) ^ (w15_ >> 3)) + w[((i) + 9) & 15]        \
                     + (ROR32(w2_, 17) ^ ROR32(w2_, 19) ^ (w2_ >> 10));                           \
    } while (0)

#endif
