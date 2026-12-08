# PQAI-Bitcoin

Practical, quantum safe Bitcoin transactions with SegWit support and mempool propagation.

## Introduction

QSB proposes one-time signatures for Bitcoin using existing Script instructions, without relying on the hardness of
elliptic-curve discrete logarithms. Our construction generalizes QSB and varies the signing predicate, its
difficulty, and the number of repetitions to obtain three concrete advantages:

* **Faster signing at the same security level.** At a 124-bit classical forgery target, our legacy lock requires
  2^28.7 expected signing trials, compared with 2^48.9 for the QSB parameters at about 120 bits: about a million
  times fewer. Assuming comparable cost per trial, QSB's reported cost of roughly $300 per signature falls below a
  tenth of a cent. A spend at that level was found in Python on 4 CPU cores in 97 seconds on regtest, and 33 with
  the GPU search on one RTX 5090 in 0.8 seconds on average in the solver; the estimate is about 5 minutes on a
  MacBook M3, against 7 to 14 days for QSB on one RTX 4090.
* **A flexible tradeoff between signing time and forgery resistance.** The new predicate has adjustable difficulty,
  allowing lower forgery targets to give substantially faster signing. The legacy lock comes at seven levels, from 92
  to 140 bits, and the P2WSH lock at eight, from 64 to 92 bits. At 100 bits the legacy lock requires about 2^26.1
  signing trials, about 40 seconds on a MacBook M3.
* **SegWit compatibility with mempool propagation.** A further instantiation supports SegWit v0, whereas original QSB
  requires legacy Script. Its spends are standard, so any node relays them. At an 80-bit classical forgery target it
  requires about 2^37.9 signing trials: about 71 seconds on one RTX 5090 at the measured rate, and about 4 hours on a
  MacBook M3. Two spends at that level on regtest took 30 and 46 seconds on an RTX 5090.

## Experimental software

**This is experimental software. Do not trust it with coins you cannot afford to lose.**

* Nothing here has been audited.
* The forgery figures rest on our security arguments and on the assumptions in [`docs/security.md`](docs/security.md).
  No proof has been machine-checked for these scripts.
* The legacy lock's list selections have no clamp; that every accepted spend selects the disclosed entries is an
  argument, tried by the tests, not a proof.
* A mistake in a script, in key generation, or in the handling of `lock.json` can lose the coins for good.
* Secrets are stored in plaintext in this demo, so it should not be used to secure large sums.
* The time estimates below are loose.

Run every step on regtest first, then lock a small amount.

## The locks and their levels

A level is the classical forgery work, in bits: a forger who holds the openings of one spend succeeds with chance at
most 2^-level a try. The signer's tries are the expected tries to find a spend.

**SegWit: the P2WSH lock** ([`docs/p2wsh.md`](docs/p2wsh.md)). The spend is standard: any
node relays it.

| level | positions | commitments | lengths of T | signer's tries | RTX 5090 | MacBook M3 |
|---|---|---|---|---|---|---|
| 64 | 10 | 90 | 2 × 58, 8 × 59 | 2^21.89 | under a second | under a second |
| 68 | 9 | 121 | 3 × 58, 6 × 59 | 2^25.22 | under a second | 2 s |
| 72 | 10 | 90 | 3 × 58, 7 × 59 | 2^29.89 | under a second | 58 s |
| 76 | 9 | 121 | 4 × 58, 5 × 59 | 2^33.22 | 3 s | 10 min |
| 80 | 10 | 90 | 4 × 58, 6 × 59 | 2^37.89 | 71 s | 4.2 hours |
| 84 | 9 | 121 | 57, 3 × 58, 5 × 59 | 2^41.22 | 12 min | 42 hours |
| 88 | 10 | 90 | 57, 3 × 58, 6 × 59 | 2^45.89 | 5.0 hours | 44 days |
| 92 | 9 | 121 | 56, 3 × 58, 5 × 59 | 2^49.22 | 51 hours | 447 days |
| clamped, 80 | 10 | 88 | 4 × 58, 6 × 59 | 2^38.23 | 89 s | 5.3 hours |

Every script has 201 operations and 2,165 to 2,861 bytes. The clamped lock is the first setting, with a clamp on the
last index, and the one spent on mainnet. The forger's exact bounds are in [`docs/p2wsh.md`](docs/p2wsh.md).

**Legacy: the lock with four components** ([`docs/legacy.md`](docs/legacy.md)). A nonce component and three subset
components over one list of secrets, each with its own vector of committed scalars. Both transactions are nonstandard
and go to a miner directly.

| level | D | list, openings | scalars | signer's tries | RTX 5090 | MacBook M3 |
|---|---|---|---|---|---|---|
| 92 | 57, 57, 57, 57 | 206; 4, 4, 4 | 30, 37, 40, 43 | 2^19.80 | under a second | under a second, Python |
| 100 | 56, 57, 57, 57 | 206; 4, 4, 4 | 30, 37, 40, 43 | 2^26.11 | under a second | 37 s, Python |
| 108 | 56, 56, 57, 57 | 206; 4, 4, 4 | 30, 37, 40, 43 | 2^27.25 | under a second | 94 s, Python |
| 116 | 56, 56, 56, 57 | 206; 4, 4, 4 | 30, 37, 40, 43 | 2^28.05 | under a second | 3 min, Python |
| 124 | 56, 56, 56, 56 | 206; 4, 4, 4 | 30, 37, 40, 43 | 2^28.71 | under a second | 5 min, Python |
| 132 | 55, 56, 56, 56 | 222; 4, 4, 4 | 48, 26, 26, 27 | 2^35.15 | 11 s | 5.4 hours, Python |
| 140 | 56, 56, 55, 55 | 230; 3, 4, 5 | 28, 29, 30, 28 | 2^41.27 | 17 min | 16 days, Python |

Every script has 198 or 199 operations and 9,987 to 10,000 bytes. The exact figures are in
[`docs/legacy.md`](docs/legacy.md), with two earlier designs.

**Where the times come from.** All of them are estimates: the signer's expected tries at rates measured before.
[`qsb2/estimates.py`](qsb2/estimates.py) names each rate, and `python3 -m qsb2 count` prints both tables.

* *RTX 5090.* The solver in `solver/` was measured on one RTX 5090: 3.6 billion tries a second for the P2WSH lock
  over whole spends; for the legacy lock, at level 124, 3.77 billion nonce tries and 502 to 516 million subset tries a
  second. The legacy column, like the spends below, counts the search in the solver; starting the solver adds about
  0.25 s a run, four to seven runs a spend at level 124.
* *MacBook M3.* A loose estimate from earlier benchmarks. The P2WSH search, built with the ARM SHA-256 instructions,
  ran at 16 to 18 million tries a second on the 8 cores of a MacBook Pro M3; the column takes 17 million. The legacy
  column is the Python search: one core here does about 362,000 nonce tries and 245,000 subset tries a second, and
  the column takes 8 M3 cores as 5.5 times one. Expect a factor of two either way.

## Build

Python 3.12 or later, with no packages. For the rest:

```sh
solver/build.sh                           # the solver: the CPU build, the ARM build on Apple silicon, the GPU build where nvcc is found
(cd verifier && cargo build --release)    # Bitcoin Core's consensus library, for the checks; needs Rust and a C++ compiler
python3 tests/run.py                      # the quick tests, about a minute
python3 -m qsb2 count                     # every lock: bytes, operations, figures, times
python3 -m qsb2 legacy rate               # the legacy search's rates on this machine, and the time to sign each level
```

The spend commands run Bitcoin Core's consensus library on every spend before they write it, when `verifier/` is
built. Build it.

## How to spend

**On regtest first.** With Bitcoin Core's `bitcoind` in `BITCOIN_BIN`, a demo builds a lock, funds it, finds the
spend, checks it and mines it on a private regtest node:

```sh
export BITCOIN_BIN=/path/to/bitcoin/bin
python3 -m qsb2 p2wsh demo --level 68 --real        # a P2WSH lock at its real lengths: seconds on a CPU
python3 -m qsb2 legacy demo --level 124 --D 58     # the legacy lock at a low-work length: seconds
python3 -m qsb2 legacy demo --level 124 --D 56     # the legacy lock at its real lengths: seconds with the GPU build
python3 tests/run.py --regtest                      # every demo the tests run
```

**A P2WSH lock.**

```sh
python3 -m qsb2 p2wsh new lock.json --level 80      # prints the address to fund
# fund that address once, from any wallet; save the funding transaction's hex as fund.hex
python3 -m qsb2 p2wsh spend lock.json --outpoint TXID:VOUT --amount SATS --to ADDRESS --fee SATS --funding fund.hex
bitcoin-cli sendrawtransaction $(cat lock.spend.hex)
```

`spend` searches with the GPU build when there is one, then the ARM build, then the CPU build. The spend is about
1,130 vB and standard, so any node relays it.

**A legacy lock.**

```sh
python3 -m qsb2 legacy new lock.json --level 124    # or another level of the table
python3 -m qsb2 legacy fundtx lock.json --input TXID:VOUT --input-sats S --value V --change ADDRESS --fee F > fund.unsigned.hex
bitcoin-cli signrawtransactionwithwallet $(cat fund.unsigned.hex)    # save the signed hex as fund.hex
python3 -m qsb2 legacy spend lock.json --funding fund.hex --to ADDRESS --fee F
```

An ordinary wallet cannot pay a bare script, so `fundtx` builds the funding transaction. It can also sign it with the
key of an ordinary P2WPKH output (`--key`, see [`docs/legacy.md`](docs/legacy.md)). The funding output holds the whole
script, about 10,000 bytes, so the funding transaction alone costs about 40,000 sats at 4 sat/vB. Both transactions
are nonstandard: send the funding and then the spend to a miner that takes nonstandard transactions. `spend` searches
with the solver when one is built (`--solver PATH`, or `--python` for the Python search). Levels up to 124 take
minutes in Python; 132 and 140 need the GPU build.

**Secrets and one use.** `lock.json` holds the secrets. It is written with mode 600; never commit it or send it. A
lock is spent once. The tools refuse a second, different spend, which would show more openings.

## What has run

* The clamped P2WSH lock: spent on mainnet in blocks 978,245 and 978,324 ([`docs/mainnet.md`](docs/mainnet.md)).
  `python3 -m qsb2 check-mainnet` checks both spends from public data.
* P2WSH levels 68 and 72 at their real lengths, with the CPU build, and three spends of level 80 with the GPU build:
  relayed and mined on regtest.
* The legacy lock at level 124, at its real lengths: found in Python on 4 cores in 97 s, accepted by Bitcoin Core's
  consensus library and mined on regtest. With the GPU build on an RTX 5090, 33 spends at level 124 (0.8 s on
  average in the solver) and three at level 132 (7.6 to 19.5 s), found, checked and mined on regtest. Level 140 has
  not been spent.
* Two earlier legacy designs, spent on regtest; for one of them a spend at real lengths found on an RTX 5090 is
  checked here from its data.

## Layout

| path | what it is |
|---|---|
| `qsb2/predicate.py` | the short-distance predicate and its ECDSA form; the correction delta; the chances of a try |
| `qsb2/p2wsh.py` | the P2WSH lock and its levels: key generation, script, digests, the signer's test, witness |
| `qsb2/legacy_four.py` | the legacy lock with four components and its levels: script, figures, search on every core, scriptSig |
| `qsb2/legacy_scalars.py`, `legacy_shared.py` | two earlier legacy designs with three components, for reference (`docs/legacy.md`) |
| `qsb2/estimates.py` | the rates measured before, and the time estimates from them |
| `qsb2/solver.py` | the P2WSH lock's jobs for the solver, and its runs |
| `qsb2/legacy.py`, `legacy_solver.py` | parts the legacy locks build on: the spend transaction and its digests, the dummy signatures, a model of the stack, and the solver's legacy jobs |
| `qsb2/model.py` | a model of every script with Bitcoin's consensus limits, as a second check |
| `qsb2/check.py` | Bitcoin Core's consensus library through `verifier/`, and a regtest node |
| `qsb2/ecc.py`, `script.py`, `tx.py` | secp256k1 and ECDSA, Script, transactions and their two digests, addresses |
| `qsb2/cli.py` | the commands of `python3 -m qsb2` |
| `solver/` | the search kernels, GPU and CPU builds of one source |
| `verifier/` | a Rust check through libbitcoinconsensus |
| `tools/stack_search.py` | the fewest stack operations for the parts of the lock with committed scalars, by exhaustive search |
| `mainnet/` | the fundings and the spends of the P2WSH locks on mainnet, as hex |
| `docs/` | [`p2wsh.md`](docs/p2wsh.md), [`legacy.md`](docs/legacy.md), [`security.md`](docs/security.md), [`mainnet.md`](docs/mainnet.md) |
| `tests/run.py` | the tests |

## Terms

The terms: an opening, its commitment, a position, the short signature T and its exact length D, the
signer and the forger; for the legacy lock, the transaction-only component and the subset components. The solver's
source calls a position a gate and the commitments a pool.

## What is checked, and what is not

* Every script: within 201 operations and 10,000 bytes, and the clamped P2WSH lock at its expected byte and
  operation counts. The P2WSH script of the mainnet spend is rebuilt byte for byte from its commitments
  and key.
* The figures, recomputed from the formulas: the correction delta, the forger's bound, the signer's tries, and the
  legacy rows. `python3 -m qsb2 count`.
* Spends of every lock: accepted by Bitcoin Core's consensus library and a model of the script, refused when
  changed, and mined on regtest.
* Not here: machine-checked proofs, and a GPU search for the lock with committed scalars. A quantum attacker's search
  is not counted in the figures.
