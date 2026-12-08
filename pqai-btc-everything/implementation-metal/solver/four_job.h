/* four_job.h: the layout of a job of the legacy lock with four components (qsb2/legacy_four.py), for the solver.
 *
 * Mode 7, the nonce component: a DevJob (shared.h) as in mode 5. Digest 0 of position 0 is z1 (the whole script),
 * digest 1 is z0 (after the first separator), both cut at the sequence number; g_bound[0] and g_floor[0] are T's exact
 * length; p_targ[0 .. p_ntarg) are the keys of the component's table, sorted (Lock.table(0)).
 *
 * Mode 8, a subset component, below. z0 is fixed for the transaction. z1 hashes the script code from the first
 * separator with `picks` of its dummy-signature pushes deleted, chosen among the n_pos not taken yet. A try is a subset
 * by its rank in lexicographic order of the positions. As mode 6: the hash state before each push, the shared end of
 * the preimage from q on, and the tables the loader derives from them. One nonce a job.
 *
 * Plain C, included by the host code and by the kernels; the integer types are macros (shared.h).
 */
#ifndef QSB_FOUR_JOB_H
#define QSB_FOUR_JOB_H

#include "shared.h"

#define MODE_FOUR_NONCE 7
#define MODE_FOUR_SUBSET 8
#define FOUR_ENTRIES 256                     /* dummy-signature pushes a subset component chooses among, at most */
#define FOUR_PICKS 8                         /* pushes a subset deletes, at most */
#define FOUR_TARG 128                        /* keys of a component's table: two for each of its scalars */
#define FOUR_PUSH 10                         /* a dummy signature's push: 0x09 and nine bytes */
#define FOUR_BASE_MAX 10240                  /* bytes of the script code from the first separator */
#define FOUR_FULL_MAX (FOUR_BASE_MAX / 64 + 8)
#define FOUR_POST_MAX 4096                   /* 32-bit words of the shared end of the preimage */

typedef struct {
    QSB_U64 z0[4];                           /* the component's second digest, below n */
    QSB_U64 bound[4], floor_[4];             /* T has exactly D bytes: floor < u <= bound */
    QSB_U64 targ[FOUR_TARG][4];              /* the table's keys, sorted */
    QSB_U32 n_targ, n_pos, picks, base_len;
    QSB_U32 cofs, q, n_post, pad;            /* cofs: message offset of base[0]; q: where post starts */
    QSB_U32 pos[FOUR_ENTRIES];               /* offsets in base of the pushes not taken, ascending */
    QSB_U32 mid[FOUR_ENTRIES][8];            /* the hash state at the block boundary before pos[k] */
    QSB_U32 mid_at[FOUR_ENTRIES];            /* the message offset of that boundary */
    QSB_U64 binom[FOUR_ENTRIES + 1][FOUR_PICKS + 1];
    QSB_U32 bw[4][FOUR_BASE_MAX / 4 + 1];    /* bw[o][i]: the four bytes of base from 4 i + o, big-endian */
    QSB_U32 post_kw[FOUR_POST_MAX / 16][64]; /* K + W of each block of post */
    QSB_U32 full_kw[FOUR_FULL_MAX][64];      /* K + W of each block before q once every deletion lies behind it */
    unsigned char base[FOUR_BASE_MAX];
} FourSubJob;

#endif
