# Legacy and SegWit PQSB on a MacBook's GPU, the Metal builds of `implementation-app/`

The searches of both locks on the GPU of an Apple M3, through the Metal build of the solver, `search_metal`, in
`implementation-app/`: the legacy lock with four components, and the P2WSH lock (mode 4). These are the M3 GPU
figures the paper uses. Marks: **[measured]** ran on this machine; **[estimate]** is computed from measured rates.

Most spends below ran on the Metal build from before the solver optimisations. `implementation-app/` now has a faster
`search_metal` (`implementation-app/docs/bench-macbook-metal.md`, "A faster search_metal"), measured on this machine
beside the build before: 1.57 times the nonce rate (53.3 million tries a second), the same subset rates, and 1.31
times the SegWit rate (51.2 million). Each table of spends has a last column **at the faster build [estimate]**: each
component's time in the solver divided by its own ratio of the two rates (nonce 53.31 / 34.05, subsets 12.12 / 12.16,
11.98 / 12.00 and 11.81 / 11.83, SegWit 51.23 / 38.92). The measured times stay as they ran.
Every spend ran on a local regtest node; nothing went to mainnet.

**Keep apart from `macbook-m3-metal.md`.** That report's rates (33.67 million nonce tries a second) and its spends
(the fastest four of eight, 22.9 s) came from an earlier build, the one in `implementation-metal/`, which used its
own job format. Nothing below mixes in those figures.

## The build

* The code: `implementation-app/` as it was before the solver optimisations. Since then only the Metal kernels and
  their host code have changed (`solver/search.metal`, `metal_shim.h`, `metal_runtime.mm`, `search_metal.cpp`); the job
  files, the records and the hits are the same.
* Binary: `solver/search_metal`, built by `solver/build.sh` on Apple silicon. There was no Xcode, so Metal compiles
  the kernels (`solver/search.metal`) when the program starts.
* Jobs: legacy jobs written by `qsb2/legacy_four_solver.py`, P2WSH jobs by `qsb2/solver.py`: the same jobs the CUDA
  build reads.
* A rebuild of the sources that ran was checked to give the same machine code, data and embedded kernel source as the binary
  that ran; two builds of the same sources do not give byte-identical files, so the sources are the reference.
* The build's own record is `implementation-app/docs/bench-macbook-metal.md`.

## The machine

MacBook Pro 14-inch, Nov 2023 (`Mac15,3`), Apple M3 (8 CPU cores, 10-core GPU, Metal 3), 8 GB, macOS 15.6.1, Apple
clang 14.0.3, on mains power. Bitcoin Core 28.1 on regtest; the consensus library from `verifier/`
(`bitcoinconsensus` 0.106.0+26.0).

## Legacy: rates at level 124 [measured]

`python3 -m qsb2 legacy rate --solver solver/search_metal`, one round: the nonce component over all 4,294,967,280
sequence numbers of a locktime, each subset component over 2^30 tries. Millions of tries a second:

| nonce | subset 1 | subset 2 | subset 3 |
|---|---|---|---|
| 33.4 | 12.0 | 12.2 | 11.7 |

## Legacy: spends at level 124 [measured]

Five runs of `python3 -m qsb2 legacy demo --level 124 --D 56 56 56 56`: every run made, none left out, each with a
new lock. The time in the solver is the GPU's search; the whole search also counts the jobs Python writes and the
start of each solver run. Tries count up to each hit. The expected tries are 2^28.71.

| run | in the solver | nonce + subsets 1, 2, 3 | whole search | tries | txid (regtest) | at the faster build: in the solver, whole search |
|---|---|---|---|---|---|---|
| 1 | 23.0 s | 4.6 + 4.9 + 4.9 + 8.6 s | 23.5 s | 2^28.16 | `384d55afe0b56eac92a493c6f1c6650deb0f52b42b6e5947ca59735f3474082a` | 21.4 s, 21.9 s |
| 2 | 16.5 s | 10.1 + 1.6 + 3.2 + 1.6 s | 16.9 s | 2^28.40 | `1061c5efb39e38fcd45ae9f16f7c387d857ec298eb61d9f38a2c95b200c681d1` | 12.9 s, 13.3 s |
| 3 | 10.1 s | 3.6 + 3.2 + 1.7 + 1.6 s | 10.4 s | 2^27.03 | `1662ebd95d853406ef7ada8ba6aee9bad70f9f782385059c79d3606938e72155` | 8.8 s, 9.1 s |
| 4 | 14.0 s | 6.1 + 1.7 + 1.6 + 4.6 s | 14.3 s | 2^27.91 | `3485074fe9762432e0a1200c4e1f07115b50b6d3574934bcb47c1048fca331e4` | 11.8 s, 12.1 s |
| 5 | 19.9 s | 7.1 + 8.0 + 1.6 + 3.2 s | 20.2 s | 2^28.37 | `d8370d5c4b36444b8f99cf9d987bac64b2922190307e0cc84882f492272ea0c0` | 17.4 s, 17.7 s |

In the solver: mean 16.7 s, median 16.5 s, range 10.1 to 23.0 s. Whole search: mean 17.1 s, median 16.9 s, range
10.4 to 23.5 s. At the faster build **[estimate]**: in the solver, mean 14.4 s, median 12.9 s, range 8.8 to 21.4 s;
whole search, mean 14.8 s. Each spend was accepted by the model and by the consensus library, the same scriptSig paying one
satoshi less was refused by both, and the spend was mined with `generateblock`; as every legacy spend, it is
nonstandard for mempool relay (`scriptsig-size`). A subset component takes at least about 1.6 s here, one launch of
2^24 tries.

The five took 2^28.05 tries on average against 2^28.71 expected, and all five came in under the expectation, which
happens about one time in ten. At the rates above the expected search is 26 s. The 16.7 s mean is a fast sample, not a
faster build; since no run was left out, it is not biased by selection, unlike the earlier build's fastest four.

## Legacy: a spend at level 132 [measured]

One run of `python3 -m qsb2 legacy demo --level 132 --D 55 56 56 56`, with a new lock. The expected tries are
2^35.15, about 19 minutes at the rates above.

| in the solver | nonce + subsets 1, 2, 3 | whole search | tries | txid (regtest) | at the faster build: in the solver, whole search |
|---|---|---|---|---|---|
| 43.6 s | 28.1 + 3.2 + 6.2 + 6.1 s | 44.0 s | 2^30.34 | `14e43f1fb639453e1ab3e0f5cac1f77347a4a08e700c99f433cc385d2bc83d97` | 33.5 s, 33.9 s |

Accepted by the model and the consensus library, refused by both with one satoshi less, and mined. **A lucky draw:**
nearly all of level 132's work is the nonce component, 2^35.14 tries expected, and this run found its nonce after
2^30.18, about one thirtieth of that, which happens in about one search in 30. The 19-minute estimate is the figure to
quote.

## Legacy: time to sign each level [estimate]

The expected tries of each component (`Lock.figures()`) at the rates above, and at the faster build's (53.3 million
nonce tries a second; 12.1, 12.0 and 11.8 million subset tries). Level 132 uses level 124's rates, and the (3, 4, 5)
settings the t = 4 rates; neither set of rates was measured here.

| level | expected tries | search_metal, the build of these spends | search_metal, the faster build |
|---|---|---|---|
| 92 | 2^19.80 | under a second | under a second |
| 100 | 2^26.11 | 2 s | 1 s |
| 108 | 2^27.25 | 8 s | 7 s |
| 116 | 2^28.05 | 15 s | 14 s |
| 124 | 2^28.71 | 26 s | 24 s |
| 124, K = 157 | 2^34.32 | 14 min | 11 min |
| 124, K = 110 | 2^42.40 | 51 hours | 34 hours |
| 132 | 2^35.15 | 19 min | 12 min |
| 132, alternative (3, 4, 5) | 2^34.87 | 27 min | 23 min |
| 140 | 2^41.27 | 24.7 hours | 17.0 hours |

At level 124 the expected 26 s is 6.0 s of nonce tries and 9.6, 6.2 and 4.3 s for the three subset components; at the
faster build, 24 s: 3.7 s of nonce tries and 9.5, 6.3 and 4.2 s.

## SegWit: spends at levels 64 and 68 of the lock without pins [measured]

These spends are of the P2WSH lock without pins, the first SegWit PQSB, which `implementation-app/` no longer builds
(`implementation-app/docs/p2wsh.md`). Its lock now has pins: the next section. Mode 4 runs the same gates for both.

`python3 -m qsb2 p2wsh demo --level 64 --real` and `--level 68 --real`, five runs each, every run made, each with a
new lock, found by `search_metal` (mode 4). The solver tries locktimes from 500,000,000 at sequence number 1, 2^24 a
launch, and stops at the end of the launch with a hit, so the tries searched are whole launches; the tries to the hit
are the hit's locktime less 499,999,999. The time in the solver is from the solver's own clock.

Level 64: 90 commitments, 2 × 58 then 8 × 59 bytes, a 2,205-byte script; 2^21.89 tries expected.

| run | tries searched | in the solver | tries to the hit | txid (regtest) | at the faster build |
|---|---|---|---|---|---|
| 1 | 16,777,216 | under 1 s | not kept | not kept | under 1 s |
| 2 | 16,777,216 | 0.43 s | 2^17.95 | `a5514a838e1694e4bb255ec29e5c289ecce01f4cfe236fe9306d175ab56742c7` | 0.33 s |
| 3 | 33,554,432 | 0.88 s | 2^24.37 | `215620f3b84a55517084fcdb3702ed0bdfd7f84e5639aee87a89ad9470a88458` | 0.67 s |
| 4 | 16,777,216 | 0.44 s | 2^15.67 | `a3c4f4961da06cf0c6fe1c0383fb5d68f29aff5feb8998569d49890ff3d670f8` | 0.33 s |
| 5 | 16,777,216 | 0.44 s | 2^19.60 | `3931c008b1a23934ccda96be791cd9708811cd210c791b354aa077b72a14dd21` | 0.33 s |

Level 68: 121 commitments, 9 positions at 3 × 58 then 6 × 59 bytes, a 2,861-byte script; 2^25.22 tries expected.

| run | tries searched | in the solver | tries to the hit | txid (regtest) | at the faster build |
|---|---|---|---|---|---|
| 1 | 100,663,296 | 2.50 s | 2^26.51 | `ed24cfdec31ab4abfde73ae527a1a5526f527da5682a7dba70df1db7915b8df7` | 1.90 s |
| 2 | 67,108,864 | 1.80 s | 2^25.81 | `7a3609d7af07c741422e5ce5a5d5ba40e4e1d39801a757bc2b7bfccc59c7e41f` | 1.37 s |
| 3 | 33,554,432 | 0.84 s | 2^24.94 | `232f2ae1b36f29aeefe6138444e8d18ebd87a9d723e37f69c648a7c41490b1ad` | 0.64 s |
| 4 | 33,554,432 | 0.84 s | 2^24.05 | `6cc9c0c727882474b43760855fe5aafa9c773afc06326f715ee53eba828985ad` | 0.64 s |
| 5 | 67,108,864 | 1.67 s | 2^25.69 | `539db55b5143b2a650d038e64638f445c63d50adf10f4014d27dedf389b946b5` | 1.27 s |

Each spend had 52 witness items and 1,130 vB at level 64, 47 and 1,246 vB at level 68. Each was accepted by the
model, by the consensus library and by the mempool under the default relay rules; the same witness paying one satoshi
less was refused by both checks; and the spend was mined. Mean tries to the hit: 2^22.44 at level 64 over four runs,
2^25.62 at level 68 over five.

**The rate.** Over the nine runs whose times were kept, 385,875,968 tries in 9.84 s in the solver: 39.2 million
tries a second, 37.3 to 40.3 million a run; the estimates take 39 million. This is close to how the RTX 5090's 3.62
billion was measured, over whole spends, but over far fewer tries: each spend here took under 3 s, so the rate
includes the start of each launch. The ARM build with the SHA-256 instructions (`search_armsha_cpu`), on the M3's
8 CPU cores, did 16 to 18 million.

## SegWit with pins: spends at level 80 [measured]

`python3 -m qsb2 p2wsh demo --level 80 --real` on the lock with pins (`implementation-app/docs/pins.md`, which has the
whole record): 79 commitments, 9 positions, 4 pinned, 56 then 8 × 59 bytes, a 1,985-byte script; 2^31.79 tries
expected. Every run made, each with a new lock: five on the Metal build of the spends above, then two on the faster
build. The tries are counted to the end of the solver's last launch.

| run | build | tries | in the solver | txid (regtest) | at the faster build [estimate] |
|---|---|---|---|---|---|
| 1 | before | 2^24.00 | 0.44 s | `d77a4fc9c735016617405b9318538859d28b30d260dfa049133d41b7855be264` | 0.34 s |
| 2 | before | 2^32.11 | 116.54 s | `a74caddce2bb09e0c5b81e0e41c8e854c8fd8eb948186e2e787d0bd7187f2c60` | 90.34 s |
| 3 | before | 2^27.70 | 5.41 s | `2690c4940bf55c85794749f1fbb6a20bf5d082bd3200aa7a6ff4c3f08377f25c` | 4.19 s |
| 4 | before | 2^29.36 | 17.20 s | `874016bc5e0a8aa7fe9ac6b6bc89ac4f04a499c06ba1c873b93b3ae2b3daf8ba` | 13.33 s |
| 5 | before | 2^32.16 | 119.82 s | `f11b36f0fa831a026a3f0a17f42d0b04281f098295600fcee4536bf5e6da78fa` | 92.88 s |
| 6 | faster | 2^31.90 | 77.92 s | `345d41ba5a4452841e66598c9a2dc8f60fd2d95fa31a16fbd816f835d8857126` | measured |
| 7 | faster | 2^31.86 | 75.37 s | `51f6464dcc2468cbd4642d44c076b6fdcc802ea905c9d7e2b8396d47f729e1b7` | measured |

Each spend had 51 witness items and 1,060 vB, was accepted by the model, the consensus library and the mempool under
the default relay rules, and was mined; the same witness paying one satoshi less was refused by both checks. The rate
of the first five: 40.0 million tries a second; of the last two, 51.6 million, 1.29 times as fast, as for the lock
without pins. The estimates in the last column divide by 1.29.

## SegWit: time to sign each level [estimate]

The lock with pins, at its five levels: the signer's expected tries at the faster build's 51.6 million tries a second,
measured over two spends at level 80. Only level 80 ran on this machine; the other rows are that rate applied to
more or fewer tries.

| level | layout | expected tries | search_metal, the faster build |
|---|---|---|---|
| 64 | 9 positions, 79 commitments, 4 pins | 2^15.79 | under a second |
| 72 | the same | 2^23.79 | under a second |
| 80 | the same | 2^31.79 | 72 s |
| 87 | 8 positions, 88 commitments, 6 pins | 2^37.79 | 77 min |
| 88 | 9 positions, 79 commitments, 4 pins | 2^39.79 | 5.1 hours |
| 95 | 8 positions, 88 commitments, 6 pins | 2^45.79 | 14 days |

The lock without pins needed 2^37.89 tries at level 80: 1.8 hours at the 39 million a second of its spends above, 82
minutes at the faster build.
