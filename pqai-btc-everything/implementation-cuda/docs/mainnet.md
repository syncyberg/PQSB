# On mainnet

## The P2WSH lock, 30 November 2026

A clamped P2WSH lock (88 commitments, 4 × 58 then 6 × 59 bytes), funded and spent on Bitcoin's main network.

| | |
|---|---|
| funding | `eba4784c157f531ea4152defaaef7fbe6ec4aba9b136c256c39709f1612eea9d`, output 6, 40,000 sats, block 978,243 |
| spend | `9e663c2323a03d2f1aa9580739eeb1b0401c2fd8ee7ba8a5fefe806e8d478448`, block 978,245, mined by Foundry USA |
| size and fee | 1,120 vB, weight 4,477; 4,488 sats, 4.01 sat/vB |
| T at positions 0 to 9 | 58, 58, 58, 58, then six of 59 bytes |
| nonce | locktime 995,695,500 and sequence number 652, with bit 31 set |
| search | 350,006,280,192 tries, 2^38.35, in 210 s on one RTX 5090: 1.66 billion a second |

The spend was made before this repository was set up, with earlier tools that build the same script and the same
solver jobs byte for byte. It was relayed by ordinary nodes and mined. Both transactions are in this folder as hex,
taken from two block explorers that agreed byte for byte.

`python3 -m qsb2 check-mainnet` checks it from those two transactions alone, with no secret: the witness script
hashes to the funded output; the script is the clamped lock's, rebuilt from its 88 commitments and its key; the model runs all
41 signature checks; each opening and T is on the fixed r, each T of its exact length; the relay limits hold; and
Bitcoin Core's consensus library accepts it where `verifier/` is built.

## The P2WSH lock again, 1 December 2026, with the faster solver

A second clamped P2WSH lock, made, searched and checked with this repository's own tools
(`p2wsh new`, `p2wsh spend` with the solver after its SHA-256 was made faster; see `solver/README.md`).

| | |
|---|---|
| funding | `792a34aeb26ba66e170aef3d6289a0f28cc614500b680b41e650f682e125cd67`, output 16, 20,300 sats, block 978,320 |
| spend | `664cbbc55362fcd6bd5dda5ae4dea346a09c911b27593a64a68f9b925e8f01ac`, block 978,324, mined by SpiderPool |
| size and fee | 1,120 vB, weight 4,477; 6,720 sats, 6.0 sat/vB; 13,580 sats paid out |
| T at positions 0 to 9 | 58, 58, 58, 58, then six of 59 bytes |
| nonce | locktime 1,029,682,765 and sequence number 624, with bit 31 set |
| search | 335,007,449,088 tries, 2^38.29, in 95 s in the solver and 104 s in all on one RTX 5090: 3.53 billion a second |

Before it was sent it was checked offline: the model, Bitcoin Core's consensus library, the relay limits, and the same
witness paying one satoshi less (refused). No node of ours was used: the funding was read from two block explorers that
agreed byte for byte, and the spend was sent through a public broadcast page and relayed by ordinary nodes. Both
transactions are in this folder as hex, `p2wsh-2-funding.hex` and `p2wsh-2-spend.hex`, and `check-mainnet` checks this
spend as it checks the first. The same search on the first build would have taken about 3 minutes at 1.66 to 1.79
billion tries a second [estimate].
