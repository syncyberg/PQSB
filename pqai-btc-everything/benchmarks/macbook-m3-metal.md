# The legacy lock on a MacBook's GPU

> **Earlier build.** These figures come from the Metal build in `implementation-metal/`, which used its own job format.
> The paper's M3 GPU figures come from a later build, the one in `implementation-app/`: see `macbook-m3-metal-main.md`.
> Do not mix the two.

The search of the legacy lock with four components (`qsb2/legacy_four.py`) on the GPU of an Apple M3, through the
Metal build of the solver, `search_metal` (`solver/README.md`). **This is an unoptimized test build.** Marks:
**[measured]** ran on this machine; **[estimate]** is computed from measured rates. Every spend ran on a local regtest
node; nothing went to mainnet.

## The machine

| | |
|---|---|
| model | MacBook Pro 14-inch, Nov 2023 (`Mac15,3`) |
| chip | Apple M3 (`machdep.cpu.brand_string`): 8 CPU cores, 4 performance and 4 efficiency; a 10-core GPU, Metal 3 |
| memory | 8 GB |
| system | macOS 15.6.1 (24G90) |
| compiler | Apple clang 14.0.3, Command Line Tools; no Xcode |
| power | on mains, low power mode off |
| other load | a browser and the window server, about 40% of a CPU core each; nothing else on the GPU |
| node | Bitcoin Core 28.1, regtest |
| consensus library | `verifier/` built with Rust 1.100.1 (`bitcoinconsensus` 0.106.0+26.0) |

## The build

`solver/build.sh` on Apple silicon builds `search_metal` beside the CPU builds. Without Xcode there is no
`xcrun metal`, so the kernels of `solver/search.metal` are built into the program as source and compiled by Metal when
it starts, in a fraction of a second once macOS has them cached. Where Xcode is installed, `build.sh` compiles them
ahead into `search.metallib`; that path was not tried here.

Settings, from a sweep on this machine at level 124 **[measured]**, one round each, 2^25 tries a subset component:

| ranks a thread (`--run`), 2^24 tries a launch | 32 | 64 | 128 | 256 |
|---|---|---|---|---|
| subset component 1, M tries a second | 10.05 | 10.55 | 10.26 | 9.96 |

With 2^22 tries a launch, one rank a thread gave 1.66 million a second and 8 ranks 6.45 million. The tries a launch
(2^20 to 2^24) and the threadgroup size (64 to 1,024) changed the rates by about 3%, within the spread between rounds.
The defaults are 64 ranks a thread and 2^24 tries a launch (`qsb2/legacy_four_solver.py`).

## Checks [measured]

* At D = 59, where about a quarter of the tries pass, the hits of `search_metal` are exactly those of Python
  (`legacy_scalars._lookup` on the digests Python computes): over 2,048 sequence numbers, and over the first, a
  middle and the last 512 ranks of each subset component, at the settings of level 124 (4 entries a component) and of
  level 140 (3, 4 and 5), with 1, 8 and 64 ranks a thread. `tests/run.py` runs these checks.
* At level 124's lengths, over the whole space of the first subset component (72,867,865 subsets) for four
  transactions: the same hits as Python, 1, 2, 0 and 7 of them.
* `python3 tests/run.py` and `python3 tests/run.py --regtest`: 0 failed.

## Rates at level 124 [measured]

`python3 -m qsb2 legacy rate --solver solver/search_metal`, three rounds: 2^30 nonce tries, and each subset component's
whole space (72,867,865, 67,331,650 and 62,117,055 subsets). Then `python3 -m qsb2 legacy rate`, the Python search on 8
processes, three rounds. Millions of tries a second:

| component | search_metal, rounds | mean | Python, 8 processes, rounds | mean |
|---|---|---|---|---|
| nonce | 33.66, 33.70, 33.66 | 33.67 | 2.20, 2.14, 2.20 | 2.18 |
| subset 1 | 11.44, 11.40, 11.44 | 11.43 | 1.96, 1.93, 1.97 | 1.95 |
| subset 2 | 11.49, 11.51, 11.22 | 11.41 | 1.62, 1.97, 1.81 | 1.80 |
| subset 3 | 11.81, 11.74, 11.01 | 11.52 | 1.81, 1.88, 1.40 | 1.70 |

## Spends at level 124 [measured]

`python3 -m qsb2 legacy demo --level 124 --D 56 56 56 56`, the level's own lengths, each with a new lock, found by
`search_metal`. The table gives **the fastest four of eight runs**. The time in the solver is the GPU's search, from
the solver's own clock; the search also counts the jobs Python writes and the start of each solver run. Tries count
whole launches of 2^24. The expected tries are 2^28.71 (`python3 -m qsb2 count`).

| time in the solver | search | tries | sequence numbers tried | txid (regtest) |
|---|---|---|---|---|
| 14.9 s | 15.3 s | 218,103,808 (2^27.70) | 1 | `8c3b16919b74445749f57703155d7ff7e9e022f63bcc8ead8d975e9643a92b3b` |
| 22.1 s | 22.5 s | 436,207,616 (2^28.70) | 1 | `809af56e1bf41ec64766958e82cde3c65e135b47a6eafe47cae720991278ec85` |
| 25.1 s | 25.6 s | 330,775,297 (2^28.30) | 2 | `fb1ba998bebcd3be70901f1d486e5f4c925876e4731e6245c986ce32a31ccf78` |
| 29.3 s | 30.1 s | 375,080,539 (2^28.48) | 3 | `11d6876593b523f6c3430d8006668c06d675c96ab8742575705ca99710de7ab7` |

Mean of these four: 22.9 s in the solver. Each spend was accepted by the model and by the consensus library, the same
scriptSig paying one satoshi less was refused by both, and the spend was mined with `generateblock`. The mempool
refuses it under the default relay rules (`scriptsig-size`), as every legacy spend: it goes to a miner directly.

## Time to sign each level [estimate]

The expected tries of each component (`Lock.figures()`) at the mean rates above, as `legacy rate` prints them. A single
search scatters widely around these figures.

| level | expected tries | search_metal on this M3 | Python on its 8 cores |
|---|---|---|---|
| 92 | 2^19.80 | under a second | under a second |
| 100 | 2^26.11 | 2 s | 33 s |
| 108 | 2^27.25 | 8 s | 76 s |
| 116 | 2^28.05 | 16 s | 2 min |
| 124 | 2^28.71 | 27 s | 4 min |
| 132 | 2^35.15 | 19 min | 4.8 hours |
| 140 | 2^41.27 | 25 hours | 14 days |

At level 124 the expected 27 s is 5.9 s of nonce tries and 10.1, 6.7 and 4.4 s for the three subset components. The
solver stops at the end of a launch, which adds about 3 s a spend.

## Not done

* No spend at level 132 or 140: their times are estimates from the rates at level 124.
* The P2WSH search (mode 4) is in `search_metal` but was not measured or spent here.
* The ahead-of-time build with `xcrun metal` and `metallib`: no Xcode on this machine.
* The CUDA build does not run modes 7 and 8 yet; `solver/four.h` and `solver/four_host.h` are written for it to include.
