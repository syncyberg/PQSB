# The GPU build of the solver, made faster

What was changed in the CUDA build of `solver/` (`search`) for modes 4, 7 and 8, and what each change gained. The
hits are unchanged: `tests/run.py` checks the build against the Python search, and every change was checked against
the CPU build and the build before it. The job files and the `JOB`, `HIT` and `DONE` records are unchanged, and so
are the CPU and Metal builds. Figures marked [measured] were measured; those marked [estimate] were worked out.

## The machine

An NVIDIA GeForce RTX 5090 (32 GB), driver 610.88, under WSL2 on Windows 11. nvcc 12.9.86, Python 3.12.

`solver/build.sh` builds `search` with no `-arch`, so it carries PTX that the driver compiles on its first start and
keeps in its cache. That code ran about 10% faster than nvcc's own code for sm_120 [measured], so the build is left
as it is. A start with an empty cache takes 4.2 s [measured]; the later ones take about 0.19 s, of which 0.155 s is
the CUDA context [measured].

## How the rates were measured

"Before" is the build before these changes, "after" the build in `solver/`. The two binaries ran in turn, one
round after the other, nothing else on the GPU. The figures in the user's brief (mode 7 3.77, mode 8 516, 505 and
502 million a second) were taken on another day; the base build measured 2 to 6% lower here, so each table below
compares builds measured side by side.

* Modes 7 and 8: `python3 -m qsb2 legacy rate --solver BUILD`, level 124. The nonce search over 2^32 tries, each
  component over 2^30, in launches of 2^24.
* Mode 8 at 2^21 tries a launch, the size the Python search asks at level 124 now that launches are sized from
  the expected tries (before, it asked 2^24): the same jobs, 2^30 tries a component, `--batch 2097152`.
* Mode 4: one transaction of a P2WSH lock of level 80 at its real lengths, 64 job files of 2^29 locktimes, 2^35
  tries in launches of 2^24. The rate is the tries over the seconds of the `DONE` record.

## Before and after [measured]

Tries a second. Median of three rounds; in brackets the rounds.

| search | before | after | gain |
|---|---|---|---|
| mode 4, P2WSH level 80 (G/s) | 3.36 (3.40, 3.36, 3.32) | 4.05 (4.02, 4.05, 4.15) | 21% |
| mode 7, level 124 (G/s) | 3.67 (3.77, 3.61, 3.67) | 4.34 (4.25, 4.34, 4.47) | 18% |
| mode 8, component 1 (M/s) | 488 (481, 488, 497) | 730 (706, 730, 741) | 50% |
| mode 8, component 2 (M/s) | 486 (488, 481, 486) | 663 (663, 663, 680) | 36% |
| mode 8, component 3 (M/s) | 479 (465, 479, 481) | 659 (659, 655, 675) | 38% |
| mode 8, component 1, launches of 2^21 (M/s) | 421 (410, 421, 433) | 624 (614, 624, 635) | 48% |
| mode 8, component 2, launches of 2^21 (M/s) | 421 (421, 417, 434) | 580 (561, 580, 580) | 38% |
| mode 8, component 3, launches of 2^21 (M/s) | 416 (416, 416, 426) | 582 (561, 582, 586) | 40% |

`legacy rate` expects a spend at level 132 in 9 s, 11 s before, and at level 140 in 13 to 14 min, 17 min before
[estimate: the expected tries at these rates].

## A whole spend by part [measured]

The search of 30 spends of a lock of level 124, the same 30 outpoints before and after, with `legacy_four_solver.search`
timed by part. No node: the search only. Seconds a spend, the mean of the 30.

| part | before | after |
|---|---|---|
| whole search | 2.54 | 2.02 |
| in the solver (the `DONE` records' seconds) | 0.84 | 0.56 |
| the solver's starts and ends: process, CUDA context, job loading, tables | 1.61 | 1.36 |
| starts a spend | 6.87 | 6.73 |
| a start, on average | 0.235 | 0.202 |
| making the jobs in Python | 0.078 | 0.078 |
| writing the job files | 0.001 | 0.001 |
| Python's check of the hits | 0.001 | 0.001 |
| making the components in Python | 0.006 | 0.006 |
| the rest | 0.004 | 0.004 |

The hits come back in another order now, so a spend may take another of several hits and the searches part ways: the
starts a spend differ a little. Two thirds of a spend are now its starts, which the Python side decides (see the last
section).

## Final runs at real difficulty [measured]

Every run, on regtest, with the solver built from `solver/` as it is here. Every spend was accepted by the model and
by the consensus library, and mined; the same spend paying one satoshi less was refused by both.

`python3 -m qsb2 legacy demo --level 124`: the demo's lock has D = 58 (2^11.8 signing trials), so its search is
mostly the solver's starts. The spend is refused by the mempool under default relay rules (scriptsig-size) and mined
with `generateblock`; one satoshi less fails at OP_CHECKSIGVERIFY, byte 38.

| run | tries | search | whole command |
|---|---|---|---|
| 1 | 8,802 | 1.2 s | 3.92 s |
| 2 | 4,012 | 1.2 s | 3.85 s |
| 3 | 4,681 | 1.1 s | 3.89 s |
| 4 | 3,915 | 1.2 s | 3.86 s |
| 5 | 3,582 | 1.2 s | 3.91 s |

`python3 -m qsb2 p2wsh demo --level 80 --real`: accepted by the mempool under default relay rules and mined; one
satoshi less fails at OP_CHECKSIGVERIFY, byte 2023.

| run | tries | search | rate | whole command |
|---|---|---|---|---|
| 1 | 483,066,380,288 (2^38.8) | 118 s | 4.09 G/s | 134 s |
| 2 | 639,497,142,272 (2^39.2) | 158 s | 4.05 G/s | 178 s |
| 3 | 111,853,699,072 (2^36.7) | 28 s | 3.99 G/s | 35 s |

## Changes kept

Each is one commit. Three interleaved rounds, the binary before the change against the one after. [measured]

1. **No stack limit**. The solver set a stack of 16 KB a thread; no kernel recurses and the largest frame,
   mode 4's, is 672 bytes, under the default of 1 KB. The limit reserved memory for every resident thread. A start
   took 0.245 s, now 0.19 s.
2. **Mode 8 in tiles**. A try's work is set by its last deletion, and with runs the 32 threads of a warp
   waited for the longest: 0.63 of the work it could do [estimate: simulated from a level-124 job]. Now the threads
   of a warp take subsets that differ only in deletion t - 3, and each tries the same values of the last deletion, cut
   into tiles of about equal work. A block with no deletion inside takes its K + W from a table made once a job (alone
   about 2% of the gain). Launches of 2^24: 0.50-0.51 G/s before, 0.67-0.74 after; launches of 2^21: 0.45 before,
   0.54 after.
3. **K + W of a gate digest's second block**. Where a digest of modes 4 and 7 takes two blocks and the
   locktime or sequence number ends in the first, the second block is the same for every try; the host makes its K +
   W once a job. Mode 4: 3.46-3.59 G/s before, 3.96-3.97 after. Mode 7: 3.87 before, 4.52 after.
4. **The top words first, mode 4**. Each try of a pool job with one scalar checks up to six targets near the
   difference, each with two subtractions modulo n. The top 64-bit words alone rule out nearly all of them; a target
   that can pass always passes this test. 2^35 tries: 8.97-8.99 s before, 8.30-8.32 after.
5. **The top words first, modes 7 and 8**. The same test before the two checks of the key lookup. Mode 7:
   4.34 G/s before, 4.43-4.47 after. Mode 8, component 1: 0.726 G/s before, 0.735-0.741 after.
6. **The two ends of a mode 8 launch on a second stream**. The pair blocks cut at the two ends of a launch
   run as runs, few threads that each take long, and the tiles waited for them. They now run beside the tiles. 2^30
   tries in launches of 2^21: 2.07-2.09 s before, 1.74-1.75 after; in launches of 2^24: 1.50-1.51 before, 1.45-1.49
   after.

## Changes tried and dropped

* Code for sm_120 from nvcc (`-arch=native` in `build.sh`): about 10% slower than the driver's code from the PTX.
  [measured]
* `__launch_bounds__(256, k)` on the kernels of modes 4 and 7, k = 1 to 4: k = 2 tied, the others were slower (2^35
  tries of mode 4: 8.90-9.27 s without, 8.94-9.31 with k = 2, 12.5-13.1 with k = 1). [measured]
* One rank a thread at the two ends of a mode 8 launch, in place of the tiles' number: 1.72-1.75 s against
  1.74-1.75, no gain. [measured]
* Removing mode 6's code for seven deletions, to shorten a start: 0.213-0.225 s a start against 0.217-0.227, no
  gain. [measured]

## Modes 5 and 6

No job of mode 5 or 6 is written any more, but they stay:

* Mode 8 runs on mode 6's code: `kernel_subset_runs` takes the two ends of each launch, and `subset_run`,
  `subset_end` and `kernel_subset` are shared. The CPU builds' wide path calls `kernel_subset` too.
* Mode 5's code is its kernel, its branch of `load_job` and its line among the launches of `main`. The CPU builds'
  branch puts its wide path directly before that line, so removing it here would break the merge of the two.
* The Metal kernels and `metal_shim.h` carry both modes, and the job layouts in `shared.h` hold their fields.
* Removing the rest saved no time a start (above).

They can go in one change, in all the builds at once, now that the three are merged.

## Where the time goes now

* Mode 4: of 9.0 s for 2^35 tries before change 4, 6.84 s was hashing, 0.43 s the search of the targets and 1.75 s
  the checks of the window [measured: the kernel cut after each part]. After change 4 the hashing is about 82% of it.
* Mode 7: of 7.73 s for 2^35 tries, 7.52 s is hashing [measured, the same way]. A try hashes two digests of two or
  three blocks; that is close to what the card does with the message schedule, about 25 G compressions a second
  [measured: a test kernel].
* Mode 8: a try now hashes few blocks of its own; much of a try's start is the unranking and the state at the block
  of deletion t - 3. Keeping that state for each pair of the first deletions and the value of t - 3 would save about
  a fifth of a try [estimate: from the blocks a try hashes]; not done.
* A launch of mode 8 still costs about 0.64 ms beyond its tries, 1.38 ms before [measured: 2^30 tries in launches of
  2^21 against 2^24].

## For the Python side (`qsb2/`), not changed here

* Starts: a spend at level 124 starts the solver about 7 times, at 0.20 s each; that is 1.36 of its 2.02 s. Each start
  pays the CUDA context, 0.155 s [measured]. Component 1 already runs over all the nonces of a batch in one start, but
  the job of components 2 and 3 depends on the subsets chosen before, so with the job files as they are each needs
  a start of its own.
* A solver that stays running and takes jobs one after another on its input would pay the context once a spend, or
  once a session: about 1.1 s of a level-124 spend [estimate: 5.7 starts of 0.20 s]. That changes how jobs reach the
  solver, so it is only described here.
* Launch sizes: the cost of a mode 8 launch beyond its tries is about half what it was (above), about 0.4 million
  tries at 0.6 G/s where it was 0.7 million [estimate: from the measured times]. The launches are sized from
  that cost (`qsb2/solver.py`, `launch_tries`), so it can take the new figure.
