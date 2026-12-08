# On mainnet

## SegWit PQSB, first version, 30 November 2026

The first version of SegWit PQSB, the P2WSH lock: 88 commitments, a clamp on the last index, and lengths of 4 × 58
then 6 × 59 bytes. Funded and spent on Bitcoin's main network. The levels of this repository no longer have the clamp
([`p2wsh.md`](p2wsh.md)); `check-mainnet` still rebuilds this version's script.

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
hashes to the funded output; the script is the first version's, rebuilt from its 88 commitments and its key; the model runs all
41 signature checks; each opening and T is on the fixed r, each T of its exact length; the relay limits hold; and
Bitcoin Core's consensus library accepts it where `verifier/` is built.

## SegWit PQSB, first version, again on 1 December 2026, with the faster solver

A second lock of the first version, made, searched and checked with this repository's own tools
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

## Legacy PQSB, level 124, 2 and 3 December 2026

**[measured]** A lock of Legacy PQSB at level 124, funded and spent on Bitcoin's main network. Both transactions are
nonstandard; both were mined by MARA Pool.

| | |
|---|---|
| lock | level 124: D = 56 at all four components, t = (4, 4, 4), a list of 206 entries, scalar vectors of 30, 37, 40 and 43; 9,987 bytes, 199 operations, as a bare output |
| funding | `7a7d29122b77a77e42b7f3f2f371ceb9d34dfcf071fdf61e899c2568793c1f21`, output 0, 66,428 sats, block 978,535, mined by MARA Pool; one P2WPKH input of 96,659 sats and no change; 10,077 vB, 30,231 sats, 3.0 sat/vB |
| spend | `ec6e77343c41b96a5bd141687aabf792ef4d2dd151bb6d439701372249b445f2`, block 978,560, mined by MARA Pool |
| size and fee | 1,749 bytes (no witness), a scriptSig of 1,665 bytes and 57 items; 5,250 sats, 3.0 sat/vB; 61,178 sats paid out to a P2WPKH address |
| nonce | locktime 500,000,000 and sequence number 296,553,743 |

* Two block explorers gave both transactions byte for byte the same. Both are in this folder as hex,
  `legacy-124-1-funding.hex` and `legacy-124-1-spend.hex`.
* `python3 tests/run.py` checks the spend from them alone, with no secret: it names the funded output; the script has
  the opcodes, numbers and push lengths of a fresh level-124 lock, 9,987 bytes and 199 operations; the model and
  Bitcoin Core's consensus library accept it; and the same scriptSig paying one satoshi less is refused by both.
* The search's machine and time are not recorded here.
