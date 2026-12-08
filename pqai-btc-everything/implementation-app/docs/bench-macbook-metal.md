# PQSB on a MacBook's GPU

The searches of both locks on the GPU of an Apple M3, through the Metal build of the solver, `search_metal`
(`solver/README.md`): Legacy PQSB, the legacy lock with four components (`qsb2/legacy_four.py`), whose jobs
`qsb2/legacy_four_solver.py` writes, and SegWit PQSB, the P2WSH lock (`qsb2/p2wsh.py`), whose jobs `qsb2/solver.py`
writes. It reads the same jobs as the CUDA build. Marks: **[measured]** ran on this machine; **[estimate]** is computed
from measured rates. Every spend ran on a local regtest node; nothing went to mainnet.

> The SegWit spends and tables below are of the P2WSH lock without pins ([`p2wsh.md`](p2wsh.md)), which SegWit PQSB no
> longer builds. Its lock now has pins ([`pins.md`](pins.md)); mode 4 runs the same gates for it, and the faster
> `search_metal` did 51.6 million tries a second on it, as on the lock without pins. `pins.md` has its spends on this
> machine.

## The machine

| | |
|---|---|
| model | MacBook Pro 14-inch, Nov 2023 (`Mac15,3`) |
| chip | Apple M3: 8 CPU cores, 4 performance and 4 efficiency; a 10-core GPU, Metal 3 |
| memory | 8 GB |
| system | macOS 15.6.1 (24G90) |
| compiler | Apple clang 14.0.3, Command Line Tools; no Xcode |
| power | on mains, low power mode off |
| node | Bitcoin Core 28.1, regtest |
| consensus library | `verifier/` built with Rust 1.100.1 (`bitcoinconsensus` 0.106.0+26.0) |

## The build

`solver/build.sh` on Apple silicon builds `search_metal` beside the CPU builds. Without Xcode there is no
`xcrun metal`, so the kernels of `solver/search.metal` are built into the program as source and compiled by Metal when
it starts. With Xcode, `build.sh` compiles them ahead into `search.metallib`; that path was not tried here.

A thread of modes 6 and 8 tries 64 consecutive ranks unless `--run` says otherwise. On this GPU 64 was the best of
1 to 256 in a sweep with the earlier Metal build (`implementation-metal/`), whose kernels do the same work: 1.7 million subset tries a second at
one rank a thread, 6.5 million at 8 (the CUDA build's default), 10.6 million at 64. **[measured, one round each]**

## Checks [measured]

* `python3 tests/run.py` and `python3 tests/run.py --regtest`: 0 failed, 0 skipped. Among them, at D = 59 for the
  sizes of levels 124 and 140, the hits of `search_metal` (with the scalar and its sign) are exactly those Python
  finds, over 4,096 sequence numbers and over three ranges of 1,024 ranks of each subset component, with runs of 1, 7
  and 16 ranks a thread; and its first hit is the Python search's first find.
* Before the first launch of each kind of job, `search_metal` checks that the GPU lays it out as the host does: the
  size and every field's offset of `DevJob` and `SubJob`.

## Legacy PQSB: rates at level 124 [measured]

`python3 -m qsb2 legacy rate --solver solver/search_metal`, one round. The nonce component over all 4,294,967,280
sequence numbers of a locktime; each subset component over 2^30 tries, its whole space as often as it takes.

| component | tries a second | tries | seconds in the solver |
|---|---|---|---|
| nonce | 33.4 million | 4,294,967,280 | 128.65 |
| subset 1 | 12.0 million | 1,073,741,824 | 89.44 |
| subset 2 | 12.2 million | 1,073,741,824 | 88.27 |
| subset 3 | 11.7 million | 1,073,741,824 | 91.56 |

## Legacy PQSB: spends at level 124 [measured]

`python3 -m qsb2 legacy demo --level 124 --D 56`, five runs, each with a new lock, found by `search_metal`. Every
run is in the table. The time in the solver is the GPU's search, from the solver's own clock, nonce and the three
subset components; the search also counts the jobs Python writes and the start of each solver run. Tries count up to
each hit. The expected tries are 2^28.71 (`python3 -m qsb2 count`).

| run | in the solver | nonce + subsets 1, 2, 3 | search | tries | nonces that passed component 0 | txid (regtest) |
|---|---|---|---|---|---|---|
| 1 | 23.0 s | 4.6 + 4.9 + 4.9 + 8.6 s | 23.5 s | 300,608,313 (2^28.16) | 2 | `384d55afe0b56eac92a493c6f1c6650deb0f52b42b6e5947ca59735f3474082a` |
| 2 | 16.5 s | 10.1 + 1.6 + 3.2 + 1.6 s | 16.9 s | 355,403,739 (2^28.40) | 1 | `1061c5efb39e38fcd45ae9f16f7c387d857ec298eb61d9f38a2c95b200c681d1` |
| 3 | 10.1 s | 3.6 + 3.2 + 1.7 + 1.6 s | 10.4 s | 137,291,113 (2^27.03) | 1 | `1662ebd95d853406ef7ada8ba6aee9bad70f9f782385059c79d3606938e72155` |
| 4 | 14.0 s | 6.1 + 1.7 + 1.6 + 4.6 s | 14.3 s | 252,696,703 (2^27.91) | 1 | `3485074fe9762432e0a1200c4e1f07115b50b6d3574934bcb47c1048fca331e4` |
| 5 | 19.9 s | 7.1 + 8.0 + 1.6 + 3.2 s | 20.2 s | 346,177,533 (2^28.37) | 2 | `d8370d5c4b36444b8f99cf9d987bac64b2922190307e0cc84882f492272ea0c0` |

Mean of the five: 16.7 s in the solver, 17.1 s for the search, 278 million tries (2^28.05). Each spend was accepted by
the model and by the consensus library, the same scriptSig paying one satoshi less was refused by both, and the spend
was mined with `generateblock`. The mempool refuses it under the default relay rules (`scriptsig-size`), as every
legacy spend: it goes to a miner directly. A subset component takes at least about 1.6 s here, a launch of 2^24 tries.

## Legacy PQSB: a spend at level 132 [measured]

`python3 -m qsb2 legacy demo --level 132 --D 55 56 56 56`, the level's own lengths, one run with a new lock, found by
`search_metal` at the same commit. The expected tries are 2^35.15, about 19 minutes at the rates above.

| in the solver | nonce + subsets 1, 2, 3 | search | tries | nonces that passed component 0 | txid (regtest) |
|---|---|---|---|---|---|
| 43.6 s | 28.1 + 3.2 + 6.2 + 6.1 s | 44.0 s | 1,356,332,053 (2^30.34) | 1 | `14e43f1fb639453e1ab3e0f5cac1f77347a4a08e700c99f433cc385d2bc83d97` |

Accepted by the model and by the consensus library, refused by both with one satoshi less, and mined. **A lucky draw:**
nearly all of level 132's work is the nonce component, 2^35.14 tries expected, and this run found its nonce after
1,218,854,382 tries, 2^30.18, about one thirtieth of that, which happens in about one search in 30. One run says little
about the mean; the 19 minutes of the estimate below is the figure to quote.

## Legacy PQSB: time to sign each level [estimate]

The expected tries of each component (`Lock.figures()`) at the rates above, as `legacy rate --solver` prints them. A
single search scatters widely around these figures.

| level | expected tries | search_metal on this M3 |
|---|---|---|
| 92 | 2^19.80 | under a second |
| 100 | 2^26.11 | 2 s |
| 108 | 2^27.25 | 8 s |
| 116 | 2^28.05 | 15 s |
| 124 | 2^28.71 | 26 s |
| 132 | 2^35.15 | 19 min |
| 140 | 2^41.27 | 24.7 hours |

## SegWit PQSB: spends at levels 64 and 68 [measured]

`python3 -m qsb2 p2wsh demo --level 64 --real` and `--level 68 --real`, five runs each, each with a new lock, found by
`search_metal` (mode 4), on Bitcoin Core 28.1. Every run is in the tables. The solver tries locktimes from 500,000,000
at sequence number 1 first, 2^24 a launch, and stops at the end of the launch with a hit, so it counts whole launches;
the tries to the hit are the hit's locktime less 499,999,999. The time in the solver is from the solver's own clock;
the run, about 7 s, also starts the node, funds the lock and mines.

Level 64: 90 commitments, 10 positions at 2 × 58 and 8 × 59 bytes, a 2,205-byte script; 2^21.89 tries expected.

| run | tries searched | in the solver | tries to the hit | txid (regtest) |
|---|---|---|---|---|
| 1 | 16,777,216 | under 1 s | not kept | not kept |
| 2 | 16,777,216 | 0.43 s | 253,107 (2^17.95) | `a5514a838e1694e4bb255ec29e5c289ecce01f4cfe236fe9306d175ab56742c7` |
| 3 | 33,554,432 | 0.88 s | 21,665,180 (2^24.37) | `215620f3b84a55517084fcdb3702ed0bdfd7f84e5639aee87a89ad9470a88458` |
| 4 | 16,777,216 | 0.44 s | 52,067 (2^15.67) | `a3c4f4961da06cf0c6fe1c0383fb5d68f29aff5feb8998569d49890ff3d670f8` |
| 5 | 16,777,216 | 0.44 s | 792,302 (2^19.60) | `3931c008b1a23934ccda96be791cd9708811cd210c791b354aa077b72a14dd21` |

Level 68: 121 commitments, 9 positions at 3 × 58 and 6 × 59 bytes, a 2,861-byte script; 2^25.22 tries expected.

| run | tries searched | in the solver | tries to the hit | txid (regtest) |
|---|---|---|---|---|
| 1 | 100,663,296 | 2.50 s | 95,830,893 (2^26.51) | `ed24cfdec31ab4abfde73ae527a1a5526f527da5682a7dba70df1db7915b8df7` |
| 2 | 67,108,864 | 1.80 s | 58,861,752 (2^25.81) | `7a3609d7af07c741422e5ce5a5d5ba40e4e1d39801a757bc2b7bfccc59c7e41f` |
| 3 | 33,554,432 | 0.84 s | 32,127,356 (2^24.94) | `232f2ae1b36f29aeefe6138444e8d18ebd87a9d723e37f69c648a7c41490b1ad` |
| 4 | 33,554,432 | 0.84 s | 17,368,466 (2^24.05) | `6cc9c0c727882474b43760855fe5aafa9c773afc06326f715ee53eba828985ad` |
| 5 | 67,108,864 | 1.67 s | 54,129,772 (2^25.69) | `539db55b5143b2a650d038e64638f445c63d50adf10f4014d27dedf389b946b5` |

Each spend had 52 witness items and 1,130 vB at level 64, 47 and 1,246 vB at level 68. Each was accepted by the model,
by the consensus library and by the mempool under the default relay rules, the same witness paying one satoshi less
was refused by both checks, and the spend was mined. Mean tries to the hit: 5.7 million (2^22.44) at level 64 over four
runs, 51.7 million (2^25.62) at level 68 over five.

**The rate.** Over the nine runs whose times were kept, 385,875,968 tries in 9.84 s in the solver: 39.2 million tries
a second, from 37.3 to 40.3 million a run. `qsb2/estimates.py` takes 39 million. The runs are short, so this rate
includes the start of each launch; the times below are extrapolated from it. The ARM build with the SHA-256
instructions (`search_armsha_cpu`), on the M3's 8 cores, did 16 to 18 million.

## SegWit PQSB: time to sign each level [estimate]

The signer's expected tries at 39 million a second, as `python3 -m qsb2 count` prints them.

| level | expected tries | search_metal on this M3 |
|---|---|---|
| 64 | 2^21.89 | under a second |
| 68 | 2^25.22 | 1 s |
| 72 | 2^29.89 | 25 s |
| 76 | 2^33.22 | 4 min |
| 80 | 2^37.89 | 1.8 hours |
| 84 | 2^41.22 | 18 hours |
| 88 | 2^45.89 | 19 days |
| 92 | 2^49.22 | 195 days |

## A faster search_metal

The sections above are the build before this work. This one is the build after it, on the same machine, the same
day, on mains power, low power mode off. Other programs were open (a browser, the desktop app); no other search ran
while measuring. Only `solver/search.metal`, `solver/metal_shim.h`, `solver/metal_runtime.mm` and
`solver/search_metal.cpp` changed. The job files and the `JOB`, `HIT` and `DONE` records are as before, and the hits
are the same: `python3 tests/run.py` and `python3 tests/run.py --regtest` end with 0 failed, 0 skipped after every
change kept, with the checks of `search_metal` and `search_armsha_cpu` run.

### Rates before and after [measured]

Three rounds each. Modes 7 and 8: `python3 -m qsb2 legacy rate --solver solver/search_metal`, at level 124, the nonce
component over 4,294,967,280 sequence numbers and each subset component over 2^30 tries. Mode 4: `search_metal` on two
job files of one level-72 lock with its real lengths (10 positions), 2^30 tries, as `qsb2/solver.py` writes them,
`--batch 16777216`.

| search | before, million tries a second | after, million tries a second | change |
|---|---|---|---|
| mode 4, level 72 | 38.80, 38.92, 38.99 | 50.70, 51.23, 51.25 | 1.31 times |
| mode 7, nonce | 33.31, 34.05, 34.11 | 53.31, 53.31, 53.31 | 1.57 times |
| mode 8, subset 1 | 11.97, 12.16, 12.16 | 12.04, 12.12, 12.12 | the same |
| mode 8, subset 2 | 11.99, 12.00, 12.00 | 11.88, 11.98, 11.97 | the same |
| mode 8, subset 3 | 11.84, 11.83, 11.68 | 11.71, 11.81, 11.83 | the same |

Mode 8 keeps its rate at a quarter of the launch size (below). A search that stops at its hit stops much sooner. A
subset component at level 92, from rank 0 with `--max-hits 1`, found its hit after 1.6 s before and 0.39 s after, the
same hit. The nonce component at level 92 found its first hit after 0.50 s before and 0.08 s after.

### The CPU build and Python on this M3 [measured]

`python3 -m qsb2 legacy rate --solver solver/search_armsha_cpu` runs each component for about 0.25 s, so its rates
scatter. The second line runs `search_armsha_cpu` directly on level-124 jobs for longer: 2^27 nonce tries and 2^25
tries of each subset component, `--threads 8 --batch 65536` as `qsb2` passes them. Mode 4: one job at level 72, 2^29
tries, `--threads 8 --batch 1048576`. All on the M3's 8 cores, three rounds.

| search | nonce | subset 1 | subset 2 | subset 3 | mode 4 |
|---|---|---|---|---|---|
| `search_armsha_cpu`, `legacy rate` | 12.71, 16.13, 16.13 | 4.37, 4.03, 4.19 | 3.88, 4.03, 4.03 | 4.03, 4.19, 3.88 | 15.30, 15.92, 15.84 |
| `search_armsha_cpu`, longer runs | 15.23, 15.66, 15.34 | 4.58, 4.46, 4.58 | 4.42, 4.33, 4.34 | 4.32, 4.32, 4.33 | |
| Python, 8 processes (`legacy rate`) | 2.17, 2.19, 2.59 | 1.97, 1.98, 2.10 | 1.90, 1.97, 1.98 | 1.97, 2.07, 2.12 | |

Million tries a second. Python on one process: 0.48 to 0.49 million nonce tries and 0.37 to 0.40 million subset tries.
On this M3, `search_armsha_cpu` is about 7 times as fast as Python on the nonce and about 2.2 times on the subsets.
`search_metal` is about 3.5 times as fast as `search_armsha_cpu` on the nonce, 2.7 times on the subsets, and 3.3 times
in mode 4.

### Spends at real difficulty [measured]

The build after, at its last commit. Every run is in the tables.

`python3 -m qsb2 legacy demo --level 124 --D 56`, five runs, each with a new lock. Tries count up to each hit.

| run | in the solver | nonce + subsets 1, 2, 3 | tries | nonces that passed component 0 | whole command | txid (regtest) |
|---|---|---|---|---|---|---|
| 1 | 22.7 s | 4.6 + 10.9 + 2.2 + 4.7 s | 442,896,220 (2^28.72) | 2 | 28.1 s | `f695da8c57c741ece8f58169d0d1b6e55b0499b5639718b704287bc108207660` |
| 2 | 21.7 s | 5.5 + 2.1 + 6.7 + 7.0 s | 459,645,268 (2^28.78) | 2 | 27.6 s | `c7f0770e4a2140917a91a9e10825f19f50740d958db5f7b79fc97203f427d304` |
| 3 | 45.3 s | 6.8 + 21.5 + 9.2 + 7.2 s | 782,934,936 (2^29.54) | 5 | 50.8 s | `017d03196cabdaf4e782057b22dd70d526d1f3084e8da3276dc3f361a2274a6f` |
| 4 | 5.7 s | 1.4 + 2.7 + 0.9 + 0.5 s | 109,170,881 (2^26.70) | 1 | 11.2 s | `5d76e49679f91fb3df61c3445f62842039c212bb2af0864ab21d4e1827e62423` |
| 5 | 12.0 s | 5.0 + 0.5 + 1.4 + 4.9 s | 335,219,691 (2^28.32) | 1 | 17.4 s | `a7355641d2b1125b0a4effc2bcf2938198e134ae7c37a68045a11425b59100ff` |

Mean of the five: 21.5 s in the solver, 426 million tries (2^28.67). These runs drew more tries than the five before
(278 million, 2^28.05), so their times do not compare directly. Over all five runs, the build after searched 19.8
million tries a second of solver time and the build before 16.7 million. Subset components of 0.5 s and 0.9 s now occur,
where every one took at least 1.6 s before. Each spend was accepted by the model and by the consensus library, the same
scriptSig paying one satoshi less was refused by both, and the spend was mined with `generateblock`.

`python3 -m qsb2 p2wsh demo --level 72 --real`, three runs, each with a new lock: 90 commitments, 10 positions at
3 × 58 and 7 × 59 bytes, a 2,205-byte script; 2^29.89 tries expected. The tries are whole launches of 2^22. The command
prints the time in the solver to the second.

| run | tries searched | in the solver | whole command |
|---|---|---|---|
| 1 | 473,956,352 (2^28.82) | 9 s | 15.4 s |
| 2 | 2,130,706,432 (2^30.99) | 42 s | 47.6 s |
| 3 | 2,189,426,688 (2^31.03) | 43 s | 48.8 s |

Each spend had 52 witness items and 1,130 vB. Each was accepted by the model, by the consensus library and by the
mempool under the default relay rules, the same witness paying one satoshi less was refused by both checks, and the
spend was mined. The command does not print the txid.

### Times to sign at the rates after [estimate]

The expected tries at the mean rates after: legacy, 53.3 million nonce tries and 12.1, 11.9 and 11.8 million subset
tries a second; SegWit, 51.0 million. The time between a hit and the end of its launch is left out: at most one launch,
0.08 s in modes 4 and 7, 0.35 s in mode 8 with the launch started ahead.

| Legacy level | expected tries | before | after |
|---|---|---|---|
| 116 | 2^28.05 | 15 s | 14 s |
| 124 | 2^28.71 | 26 s | 24 s |
| 132 | 2^35.15 | 19 min | 12 min |
| 140 | 2^41.27 | 24.7 hours | 17.0 hours |

| SegWit level | expected tries | before | after |
|---|---|---|---|
| 72 | 2^29.89 | 25 s | 19 s |
| 76 | 2^33.22 | 4 min | 3 min |
| 80 | 2^37.89 | 1.8 hours | 83 min |
| 84 | 2^41.22 | 18 hours | 13.9 hours |

At levels 124 and below, most of a legacy search is the subset components, whose rate did not change. The gain there
is the shorter launches: a component's search ends sooner after its hit.

### Changes kept [measured]

Each was measured against the build before it on fixed jobs: mode 4 at level 68 with its real lengths over 2^28 tries,
mode 7 at level 92 over 2^29, mode 8 at level 92 over each component's whole space. Three rounds, kept only when the
gain was outside the spread of the rounds.

* **K + W of a digest's second block, made on the host.** In modes 4, 5 and 7 a digest's second block holds no byte of
  the lock unless the lock crosses into it. `metal_shim.h` then makes that block's K + W once a launch, and the kernel
  compresses it without the schedule. Mode 7 from 33.4 to 51.4 million tries a second, mode 4 at level 68 from 39.2
  to 49.2. The gain is larger than the schedule's share of the work; the 32-word array the kernel built for both blocks
  likely did not stay in registers.
* **A digest's two blocks as two arrays of 16 words.** Mode 7 from 51.4 to 51.9 million, in every round; mode 4 the
  same.
* **Threadgroups of 32 threads in place of 256.** Mode 4 from 49.3 to 49.7-50.0 million, mode 7 from 51.0-51.9 to
  52.8-52.9, mode 8 from 11.6-11.8 to 12.0. Sizes of 64 to 1,024 were no better than 256. `QSB_METAL_GROUP` still overrides it.
* **Launches of at most 2^22 tries.** `qsb2` passes `--batch 16777216`, sized for an RTX 5090. `search_metal` now cuts
  it to 2^22, and the host looks for hits after each launch. The rate against the size of a launch, one round:

  | tries a launch | 2^19 | 2^20 | 2^21 | 2^22 | 2^23 | 2^24 |
  |---|---|---|---|---|---|---|
  | mode 4 | 47.9 | 48.5 | 49.2 | 49.7 | 49.9 | 50.1 |
  | mode 7 | 51.1 | 51.9 | 52.5 | 52.7 | 52.6 | 52.7 |
  | mode 8, no launch ahead | 9.9 | 10.7 | 11.2 | 11.6 | 11.8 | 11.9 |

* **The next subset launch started ahead.** In modes 6 and 8, `metal_runtime.mm` starts the launch after the current
  one before it waits for the current one, when that launch lies below the end of the job. The next call takes it
  when it asks for exactly that launch, and drops it otherwise. Mode 8 at 2^22, one job: from 11.7-11.8 to 12.0-12.1
  million.
* **Subset launches of 2^21.** With the launch ahead, mode 8 keeps 11.7 to 12.1 million at 2^21. Modes 4, 5 and 7 keep
  2^22. `QSB_METAL_LAUNCH` overrides both, for tuning.

### Tried and dropped [measured]

* Forcing the SHA-256 loops to unroll (`#pragma unroll`): no change. The compiler unrolls them already.
* Ch as g ^ (e & (f ^ g)) and Maj as (a & b) | (c & (a | b)): no change.
* The job in the `constant` address space: modes 4 and 7 up 0.5 to 1 percent, mode 8 down 2.5 percent.
* `max_total_threads_per_threadgroup(32)` on the subset kernel: no change.
* Ranks a thread in mode 8 (`--run`) of 16 to 256 at 2^24 a launch: 64 is still the best (9.6, 11.1, 11.6, 11.6, 11.1
  million at 16, 32, 64, 128, 256).
* The ahead-of-time build with `xcrun metal`: no Xcode here. It would not help: Metal keeps the kernels it compiled,
  and the second start of a build compiles in 0.00 s. Only the first run after a build pays 0.5 to 0.8 s.

Probes, not kept: kernels that stop after the digests showed where the time goes. Mode 4 with only its first position's
two digests ran at 41.7 million against 39.4 for the whole kernel, and mode 7 with only its digests at 33.8 against
33.6. The lookups and the arithmetic modulo n cost little; the SHA-256 compressions are nearly all of it. Mode 8 with
every thread reading the same block's K + W ran no faster (11.3 against 11.9), so its scattered reads are not the
limit either. A try of mode 8 at level 124 hashes about 30 blocks: the blocks from its last deletion to q, then 8 to 11
blocks of post, then the second SHA-256.

### For the Python side (not changed here)

* `qsb2/legacy_four_solver.py` and `qsb2/solver.py` pass `--batch 16777216` to every GPU build. `search_metal` now cuts
  it, so nothing is needed for Metal. The CUDA build may gain the same way; the shorter launches would cost an RTX 5090
  more of its rate.
* `legacy rate` runs a CPU build for 2^22 nonce tries and 2^20 subset tries, about 0.25 s each on this M3. Its rates
  scatter by a quarter. Some 2^26 and 2^24 would take a few seconds each and agree within a few percent.

### Not done

* No profiler: no Xcode here. Where the time goes comes from the probes above.
* Mode 5 and mode 6 were not measured. They share their code with modes 7 and 8.

## Not done

* One spend at level 132 and none at level 140 on this machine: their times are estimates.
* SegWit PQSB above level 72 on this machine: its times from level 76 up are extrapolated from the rate above.
* The ahead-of-time build with `xcrun metal` and `metallib`: no Xcode on this machine.
