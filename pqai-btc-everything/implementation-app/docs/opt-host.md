# The host side of a spend

What a spend costs outside the solver's kernels, and the pure-Python search: what was measured, what was changed, and
what is left. The code is `qsb2/`; nothing in `solver/` changed. The job files, the solver's command line and its
records are the same, and so are the scripts, the levels and the lock files. Marks: **[measured]** ran on the machine
below; **[estimate]** is computed, not run. "Before" is the code before these changes, "after" the code as it
is here.

## The machine

| | |
|---|---|
| CPU | 4 cores of an Intel Xeon at 2.1 GHz with the SHA extensions, a shared cloud VM |
| spread | about 20% from run to run |
| system | Linux 6.18, Python 3.13.18, g++ 13.3.0 |
| solver | `search_shani_cpu`, built by `solver/build.sh` from the source before these changes |
| consensus library | `verifier/`, built |
| GPU, node | none: no GPU build ran here, and no `bitcoind`, so no demo |

Every figure below is from this machine. Without a node, a spend was timed in two ways:

* **the parts**: the calls `legacy demo` and `p2wsh demo` make between the funding and the mining, in one process, a
  fresh lock for each spend: the lock, the search, the scriptSig or witness, the model, the consensus library, and the
  same spend paying one satoshi less;
* **the command**: `legacy spend` and `p2wsh spend` on a lock file, from the start of the process to its end.

## A spend by part [measured]

**Legacy PQSB, level 92, `search_shani_cpu`.** Medians of nine spends, seconds. The search itself is random: 2^19.80
tries expected.

| part | before | after |
|---|---|---|
| a lock with fresh secrets | 0.024 | 0.004 |
| the nonce job, written | 0.041 | 0.028 |
| the three subset jobs, written | 0.059 | 0.013 |
| the solver's four runs, less its own clock | 0.010 | 0.018 |
| the components set up, the hits checked, `nonce_batch` | 0.009 | 0.004 |
| the scriptSig | 0.314 | 0.038 |
| the model | 0.348 | 0.045 |
| the consensus library | 0.005 | 0.005 |
| one satoshi less: the model and the library | 0.016 | 0.005 |
| **all of it but the solver's own clock** | **0.843** | **0.158** |
| the solver's own clock, four runs | 0.98 | 0.53 |

The solver's clock has a resolution of 0.01 s a run, so its row and the one above it are uncertain by 0.04 s. The two
searches differ by chance, not by a change.

**The same with the Python search.** Medians of nine spends: the whole spend 1.70 s before and 0.79 s after; its
search 1.08 s and 0.71 s; the scriptSig, the model and the checks 0.69 s and 0.09 s.

**SegWit PQSB, level 64 at its real lengths, `search_shani_cpu`.** Medians of nine spends, seconds; 2^21.89 tries
expected.

| part | before | after |
|---|---|---|
| a lock with fresh secrets | 0.008 | 0.001 |
| one job, written | 0.009 | 0.007 |
| the hit checked in Python (`items_ok`) | 0.119 | 0.006 |
| the witness | 0.125 | 0.006 |
| the model | 0.474 | 0.064 |
| the consensus library | 0.005 | 0.005 |
| one satoshi less: the model and the library | 0.017 | 0.004 |
| **all of it but the solver's run** | **0.78** | **0.12** |

**The commands, end to end.** Medians of seven fresh locks, seconds, each a new process.

| command | before | after |
|---|---|---|
| `legacy spend`, level 92, `search_shani_cpu` | 1.53 | 0.64 |
| the same, less the solver's own clock | 0.93 | 0.23 |
| `legacy spend --python`, level 92 | 1.68 | 0.71 |
| `p2wsh spend`, level 64 at its real lengths, `search_shani_cpu` | 1.22 | 0.72 |
| `p2wsh spend --python`, test limits | 0.79 | 0.15 |

`python3 tests/run.py` took 84 s before and takes 16 to 22 s.

**What the parts were.** Most of a spend outside the solver was curve arithmetic in Python: a multiplication
inverted once a step, 5.8 ms for k G and 14.6 ms for a verification, and a legacy spend makes 41 verifications and 46
other multiplications. Next came SHA-256 in Python for the job files: 760 blocks a legacy spend, 462 now. A run of a
CPU build starts in under 0.01 s, so the solver's starts are no part of the cost here. They are on a GPU: see the end.

## The Python search's rates [measured]

**Legacy PQSB**, `legacy_four.rates` at level 124's sizes, 600,000 tries a process, 4 processes, million tries a
second. Three rounds, before and after run in turn; each cell lists its three rounds in rising order.

| component | before | after |
|---|---|---|
| nonce | 1.21, 1.31, 1.77 | 1.96, 2.22, 2.55 |
| subset 1 | 0.91, 1.08, 1.12 | 1.40, 1.55, 1.55 |
| subset 2 | 0.86, 0.90, 1.00 | 1.54, 1.66, 1.71 |
| subset 3 | 0.85, 0.91, 1.06 | 1.27, 1.43, 1.47 |

`rates` runs the workers alone. The search also sends them work in rounds, and before, a round was 4,096 sequence
numbers a process. The nonce search as the search runs it, over 2^22 tries, three rounds: 1.05, 1.06, 1.07 million a
second before; 2.50, 2.52, 2.52 after.

**SegWit PQSB**, `Lock.search`, one process, 20,000 tries, three rounds, tries a second: at level 64's lengths 50,500
to 54,600 before and 543,000 to 721,000 after; at level 68's lengths 50,400 to 51,800 and 546,000 to 749,000. At test
limits the rate is as before: there nearly every locktime passes the first position.

## Changes kept

Each is a commit; its message has the figures.

1. **Curve arithmetic.** Jacobian coordinates, a table of d 16^i G, four bits a step for another point.
   k G 5.8 ms to 0.28 ms, a verification 14.6 ms to 1.1 ms [measured]. `tests/run.py` checks the points and the verdicts
   against plain doubling and adding.
2. **SHA-256 in Python**, for the hash states in the job files: the rotations written out, no call for
   each. A nonce job 40.5 ms to 25.9 ms [measured].
3. **Subset jobs share their hash states.** The three components hash the same script code when their t_i
   are equal, and a later nonce hashes it again. Now once. The three jobs of a first nonce 41.9 ms to 18.0 ms, of a
   later nonce 29.6 ms to 5.1 ms [measured].
4. **Launch sizes from the expected tries**, and one job file a run where one is enough. Below.
5. **The Python search's workers.** A first test on a digest's first bytes, before any arithmetic; the end
   of the preimage kept as one string for each last push. The order of the tries is the same.
6. **The Python nonce search's rounds**, sized as the launches are: 2^16 tries at level 92, 2^20 from
   level 100 up.
7. **The Python P2WSH search.** The strictest position first, from two hash states; `try_tx` decides what
   passes. The solution and the count of tries are the same.
8. **The checks' script parsing.** `find_and_delete` returns at once when the push is nowhere in the script;
   `strip_separators` keeps its last results. The model of a legacy spend 53.3 ms to 45.1 ms [measured].
9. **The start of a spend command.** A table for the dummy signatures' first numbers, `predicate.delta` kept,
   `http.client` loaded when a node is called. A legacy lock from its file 16.5 ms to 3 ms; loading the commands 52 ms
   to 34 ms [measured].

The job bytes were compared with those of the code before after every change to them: 34 jobs of fresh locks, Legacy
levels 92, 124, 132 and 140 and SegWit levels 64 and 68, the same. Searches with the solver were run in pairs, before
and after on the same lock: the same sequence number, locktime, scalars and subsets each time.

## Tried and dropped

* The 64 SHA-256 rounds unrolled in generated code: 64 to 87 microseconds a block against 63 to 82 [measured]. No gain.
* The subset search's inner loop over `zip()` of its two tables, with bound methods: 368,000 to 408,000 tries a second
  against 379,000 to 412,000 [measured]. No gain.
* Four tasks a process in a round of the nonce search, so that a faster core takes more: 2.17 to 2.38 million a second
  against 2.50 to 2.52 [measured]. Slower here, where the cores are alike. Not tried on an M3, whose cores are of two
  kinds.
* A CPU launch worth 2^12 tries, from a sweep that timed launches too short to need every core: SegWit level 64 then
  took launches of 2^17 and ran at 5.1 to 5.9 million a second against 6.3 to 6.9 at 2^20 [measured]. The constant is
  2^14 now.
* Smaller launches for a CPU build at the real levels: Legacy 92 keeps 2^16, and SegWit 64 at 2^18 took 0.653 s
  against 0.680 s, mean of 14 paired searches [measured]. Within the spread: kept for the sake of one rule, no gain
  claimed.

Not tried: the curve's endomorphism for a multiplication by another point (about a third of a verification
[estimate]); the two digests of a nonce job hashed in one pass as two lanes of one integer; one pool of processes for
a whole Python search; the cheapest subsets first in the Python search, which would change the subset it finds.

## The launch policy

A run of the solver stops only at the end of a launch. With launches of b tries, a search that ends after E tries
tries about b / 2 past its hit, and pays a fixed cost for each of its E / b launches. If that cost is worth c tries, the
loss is least at b = sqrt(2 c E) (`solver.launch_tries`). For a search that may end without a hit, E is 1 / p, the
tries to a hit.

* **CPU builds.** 2 c = 2^14 tries. A launch starts its workers again: about 2.5 ms on 4 cores, 4,000 tries of mode 8
  and 14,000 of modes 4 and 7 [measured]. Launches stay within 256 and the old size, 2^16 for Legacy and 2^20 for
  SegWit. At test lengths the search of a Legacy spend at D = 58 went from 0.225 s to 0.087 s, and of a SegWit spend
  at test limits from 0.45 s to 0.017 s [measured, paired]. At the real levels nothing changed beyond the spread.
* **GPU builds.** 2 c = 2^16 tries [estimate]. No GPU build ran here. Launches stay within 256 and 2^24, so a search
  of 2^32 tries or more is asked for what it was asked before.

**What a GPU build is asked now.** `--batch`, as a power of two; before, 2^24 everywhere.

| Legacy level | nonce | components 1, 2, 3 |
|---|---|---|
| 92 | 17 | 17, 17, 17 |
| 100 | 21 | 17, 17, 17 |
| 108 | 22 | 21, 17, 17 |
| 116 | 22 | 21, 21, 17 |
| 124 | 22 | 21, 21, 21 |
| 132 | 24 | 21, 21, 21 |
| 140 | 24 | 21, 24, 24 |

At level 140 a job of component 1 holds 2,001,460 subsets, under 2^21: a launch is a whole job, as before.

| SegWit level | `--batch` | job files a run, before 32 |
|---|---|---|
| 64 | 19 | 1 |
| 68 | 21 | 1 |
| 72 | 23 | 8 |
| 76 to 92 | 24 | 32 |

A run takes the sequence numbers that hold four times the expected tries, at most 32. The order of the tries does not
change, so neither does the spend. The command line a GPU build gets was tried here with the CPU build under a GPU
build's name, on one thread: the same spends as the CPU path [measured].

**To verify on the M3, with `search_metal`.** A subset launch at level 124 becomes 2^21 tries, about 0.17 s at the
measured 12 million a second, where a launch of 2^24 took 1.4 s; the nonce's becomes 2^22, about 0.13 s. So a spend
at level 124 should lose about 2 s of its 17 s, and each component at 57 bytes (levels 92 to 116) about 1.5 s
[estimate]. SegWit level 64 becomes launches of about 0.013 s, where one launch took 0.44 s [estimate]. Not known: what
a launch costs in Metal. 2^16 tries are 0.8 ms of mode 4 there, 1 ms of mode 7 and 2.7 ms of mode 8; if a launch costs
more than half of that, the sizes are below the best ones.

**To verify on the RTX 5090.** Thirty spends of `legacy demo --level 124 --D 56` took 0.76 s in the solver and 2.36 s
in all. The time in the solver should change by milliseconds at most. A subset launch is 8 times smaller: it gains
while a launch's fixed cost stays under about 0.6 ms. A nonce launch is 4 times smaller, and mode 7 runs 7 times
faster, so it gains only under about 0.04 ms a launch; at 0.1 ms it loses about 2 ms a spend [estimate]. Mode 4 at
SegWit level 72 is the same case. At SegWit levels 64 and 68, and for a component at 57 bytes, the old launch of 2^24
was longer than the whole search, so the new sizes gain. "In all" should fall by most of the 0.13 s that Python took
to write the jobs and check the hits [estimate, from the parts above on a slower CPU]; the scriptSig and the checks,
which "in all" does not count, fall as in the tables above. The rest of the gap is CUDA's set-up, about 0.25 s for
each of the four to seven runs: no change in Python removes it.

**To verify on both.** `legacy_four_solver.rates` still asks for launches of 2^24. A run of it with `--batch` 2^18 and
2^21 beside 2^24 gives a launch's fixed cost, and with it the right value of `GPU_LAUNCH_WORTH`.

## For the solver side

Not made here; `solver/` belongs to another change.

* **One process for a spend.** Reading the next job from standard input, with the device set up once, would save
  three to six of CUDA's set-ups a spend at level 124: 0.75 to 1.5 s of the 2.36 s [estimate, from the 0.25 s a run].
  This is the largest fixed cost left on that card.
* **A launch that stops at its first hit**, by a flag the threads read. Then the size of a launch no longer matters
  for small searches, and the policy above can go.
* **The first hit of each job file**, then the next file. Component 1 could then find a subset for every waiting
  nonce in one run, and components 2 and 3 run over all of them.
* **The hash states made by the solver** when it loads a job, as it makes the schedules. Python would no longer hash
  about 460 blocks a spend, 0.04 s here [measured]. It changes the job format.
* **The CPU builds' workers kept between launches.** A launch costs about 2.5 ms on 4 cores [measured].
* **More digits in `DONE seconds=`.** It has two; four runs of a short spend are uncertain by 0.04 s.

## Not done

* No spend at level 124: without a node there is no demo, and the search alone is expected to take about 3.5
  minutes with `search_shani_cpu` on this machine [estimate, from its measured rates].
* Nothing on a GPU.
* The Python search still starts a pool of processes for each component, about 0.01 s each here [measured].
