# On mainnet

## The lock of level 80, no clamp, 2 December 2026

A P2WSH lock of level 80: 90 commitments and no clamp on the last index (4 × 58 then 6 × 59 bytes), the layout of
[`p2wsh.md`](p2wsh.md).

| | |
|---|---|
| funding | `287ee9f21a63c07d6f924ef5753461d276c02cce8fb9ee6f26e6499c193e2ad3`, output 4, 31,559 sats, block 978,454 |
| spend | `aa73b4816285c47069c989753a756c0afe24924a7140fd4456d8c1459e3bc8b7`, block 978,456, mined by Luxor (as mempool.space attributes it) |
| size and fee | 1,130 vB, weight 4,518; 3,400 sats, 3.01 sat/vB; 28,159 sats paid out |
| witness | 52 items; witness script 2,205 bytes, 201 operations |
| T at positions 0 to 9 | 58, 58, 58, 58, then six of 59 bytes |
| nonce | locktime 634,892,535 and sequence number 683, with bit 31 set |
| search | not recorded here |

Both transactions are in this folder as hex, `p2wsh-80-funding.hex` and `p2wsh-80-spend.hex`, taken from mempool.space
and blockstream.info, which agreed byte for byte. `python3 -m qsb2 check-mainnet` checks it from those two transactions alone, with no secret, rebuilding
the script from its 90 commitments without the clamp; Bitcoin Core's consensus library, built from `verifier/`,
accepts it.
