# solver

The signer's searches for both locks: one CUDA source, `search.cu`, built for a GPU with `nvcc` or for the CPU with
`g++`.

```sh
solver/build.sh          # search_cpu always; search where nvcc is on the PATH
```

| mode | lock | what a try is | jobs written by |
|---|---|---|---|
| 4 | P2WSH | a locktime | `qsb2/solver.py` |
| 5 | legacy, the transaction-only component | a sequence number, at one locktime | `qsb2/legacy_solver.py` |
| 6 | legacy, a subset component | a subset of 7 of the 150 dummy signatures, by rank | `qsb2/legacy_solver.py` |

**P2WSH.** A job holds the h + 1 digest preimages of one transaction, cut so that a try hashes only the block with the
locktime; the openings' second numbers sorted with their signs; and each position's two digests and length bounds.
The solver varies the locktime and reports a locktime at which every position has an opening, each used once.
`python3 -m qsb2 p2wsh spend` uses it by default. In the source a position is called a gate and the commitments a
pool.

**Legacy.** Mode 5 holds the component's two legacy digests, each cut so that a try hashes only the end of its
preimage from the block with the sequence number. Mode 6 holds the script code after the component's first separator,
the offsets of its 150 dummy-signature pushes, the hash state before each of them, and the end of the preimage that
every subset shares. Subsets are ranked in lexicographic order of their positions in the script
(`legacy_solver.unrank`). A thread tries 8 consecutive ranks in turn (`--run N`; `--run 1` is one rank a thread, each
hashed from the block before its first deleted push to the end) and hashes each subset only from the first deletion
in which it differs from the one before (below). A job may carry up to 8 nonces of the transaction, each with its own
z0 and its own last blocks; a try then finishes once for each, and a hit is reported as `HIT r=<rank> v=<nonce>`. These modes search
the earlier legacy lock of `qsb2/legacy.py`, with one public scalar a component; `tests/run.py` checks them against
Python. The legacy commands do not use them yet: they search the lock with committed scalars in Python. See
[`../docs/legacy.md`](../docs/legacy.md).

Python checks every report again, for every mode.

## Build used for the measured figures

| | |
|---|---|
| card | NVIDIA GeForce RTX 5090 (compute capability 12.0), Windows driver 610.88, under WSL2 |
| CUDA | 12.9.86 (`nvcc`), from conda-forge (`cuda-nvcc`, `cuda-cudart-dev`), with g++ 14.4.0 |
| GPU build | `nvcc -O3 -o search search.cu`, as `build.sh` has it: no `-arch` |
| CPU build | `g++ -O2 -std=gnu++17 -x c++ -DQSB_HOST_BUILD -pthread -o search_cpu search.cu` |

Without `-arch`, nvcc embeds code for an older target and the driver compiles it for the card at the first launch,
which takes a few seconds once. A build with `-arch=sm_120` was tried and was not faster for mode 4: 1.67 to 1.70
billion tries a second against 1.71 to 1.74 for the default build, three runs of 2^34 tries each, and both found the
same hits. So `build.sh` names no architecture. That comparison was made with the first build, before the changes below.

## How the hashing is made fast

* **The rounds unrolled.** Both compression functions unroll their 64 rounds (`QSB_UNROLL`), so the 16 words of the
  message schedule stay in registers. With a loop and a computed index into the schedule, the compiler put it in local
  memory. The function that starts at a later round guards its first 16 rounds with a test that is the same for every
  thread of a job, so it unrolls as well.
* **Shared blocks from their schedule (mode 6).** The blocks after the last deleted push are the same for every subset.
  The loader computes their whole schedule once, with the round constants added, and a try runs only the rounds
  (`sha256_compress_kw`). For the first subset component these are about 80 of a try's 100 blocks.
* **Words, not bytes (mode 6).** The loader lays the script code out as big-endian words starting at each byte offset
  modulo 4, so a word of the preimage with no deletion inside it is one load. Only a word in which a deleted push starts
  is built byte by byte.
* **Runs of consecutive subsets (mode 6).** Neighbouring ranks share their first deletions: in lexicographic order
  the last position changes at almost every step, and the one that changes only moves later in the script, with the
  positions after it set right behind it. A thread takes 8 consecutive ranks (`kernel_subset_runs`) and keeps, for each
  of the 7 deletions, the hash state at the start of the block that holds it, hashed with the deletions before it only.
  A subset resumes from the state of the first deletion in which it differs from the subset before, so most tries hash
  from the block of their last deleted push instead of their first. The blocks after the last deleted push are hashed
  by every try as before, so the first subset component, whose script code runs on through the whole second one, gains
  less than the second. The reported hits are the same for every run length: `tests/run.py` checks runs of 1, 7, 16 and
  100 against Python, and at D = 58 runs of 1, 4, 16 and 64 reported the same 24,350 hits over six ranges of 2^28
  ranks, three in each component.

* **Several nonces in one job (mode 6).** The sequence number and the locktime lie in the last blocks of a subset
  component's preimage: for the first subset component the nonces differ only in the last of its 80 shared blocks. A
  try hashes up to there once, then that block and the second hash for each nonce (`subset_end`). At 8 nonces the
  first component tries 261 million subsets a second against 303 million at one, so 6.9 times as many (subset, nonce)
  pairs. `legacy_solver.search` uses it for the first subset component; see `../docs/legacy.md`.
* **Every block after the last deletion from its schedule (mode 6).** Not only the blocks of `post`, from the end of
  the run of dummy signatures: once all 7 deletions lie behind a block, its bytes are the same for every subset at the
  same message offset. The loader computes the schedule of every such block before `q` (`full_kw`), so a try gathers
  and schedules only the blocks from its first changed deletion to its last.
* **No arrays indexed at run time in the nonce's and the locktime's digests (modes 4 and 5).** `gate_digest` wrote the
  four bytes of the sequence number or the locktime into the block at an offset known only when the kernel runs, which
  put the 32 words of the block in local memory. It now compares each word's index with that offset, so they stay in
  registers: the nonce kernel's stack frame went from 160 bytes to none. In the same way `length_window` chooses
  u = min(t, n - t) word by word instead of through a pointer.
* **One rotation fewer a round.** Σ1(e) = ROR(e ^ ROR(e, 5) ^ ROR(e, 19), 6) and Σ0(a) = ROR(a ^ ROR(a, 11) ^ ROR(a, 20),
  2), with the rotations written as the GPU's funnel shift (`__funnelshift_r`). Written with shifts, the same identity
  was 20 to 30% slower in every mode; the funnel shift with the usual form of the round gained nothing.
* **K + W four words a load.** The tables of precomputed schedules are 16-byte aligned, and `sha256_compress_kw` reads
  them as `uint4`: a load for four rounds.

Tried and not kept: forcing the hashing and arithmetic helpers inline (no change: they were inlined already); reading
the saved states of a run with compile-time indices (their 352 bytes of local memory go, but the kernel takes 141
registers and component 2 went from about 1,170 to 1,058 million a second); the same identity for the schedule's σ0
and σ1 (slower). A dedicated outer hash was not written: the second SHA-256's padding words are constants in fully
unrolled code, which the compiler folds already.

Only the nonces change the job file, at the end of a mode-6 job (their number, the block where they start to differ,
and for each further nonce its z0 and those blocks); the other tables are made when a job is loaded.

## Measured rates, RTX 5090 [measured]

Over fixed numbers of tries; two rounds each, alternating the builds. "First build" is the first build of mode 4.

| mode | batch | tries a second | first build | rounds unrolled alone |
|---|---|---|---|---|
| 4, P2WSH at its real limits, 2^34 tries | 2^24 | 3.62 to 3.63 billion | 1.79 billion | 2.42 billion |
| 5, legacy nonce | 2^24 | 3.49 billion | 1.49 billion | 2.59 billion |
| 6, legacy subset component 1 | 2^22 | 279 million | 117 million | 207 million |
| 6, legacy subset component 2 | 2^22 | 709 million | 398 million | 603 million |

A whole P2WSH search at the real limits on regtest: 2^38.70 tries in 123 s in the solver, 3.62 billion a second; with
the first build 2^38.76 tries at 1.72 billion. A try of the first subset component hashes about 100 blocks, since its
script code runs on through the whole second component; a try of the second, about 30. The rates of mode 6 above are
with one rank a thread, as before runs.

**Mode 6 with runs [measured].** At D = 55 from rank 0, as `legacy rate` measures (2^30 tries of component 1, 2^31 of
component 2), in millions of tries a second:

| ranks a thread | batch 2^22: component 1 | component 2 | batch 2^24: component 1 | component 2 |
|---|---|---|---|---|
| 1 (no runs) | 258 | 653 | 106 | 565 |
| 2 | 278 | 759 | 276 | 807 |
| 4 | 295 | 926 | 309 | 994 |
| 8 | 303 | 981 | 318 | 1,008 |
| 16 | 294 | 946 | 303 | 976 |
| 32 | 270 | 688 | 282 | 942 |
| 64 | 113 | 361 | 289 | 946 |

Runs of 8 at 2^24 tries a launch are the defaults (`SUB_RUN`, and `GPU_BATCH` in `qsb2/legacy_solver.py`). Then
`legacy rate --solver solver/search`, three rounds: 304 to 327 million a second for component 1 and 985 to 1,042 million
for component 2, against 277 and 704 million with one rank a thread. One rank a thread at 2^24 tries a launch measured
far below its rate at 2^22 for component 1 in this round; it was not looked into, since that setting is not used.

**The last four changes [measured].** The current build against the build before them, on the same fixed jobs, the two built
side by side and run in turn, three rounds each, in millions of tries a second (each round's figure, then the mean):

| search | before | current |
|---|---|---|
| P2WSH at its real limits, 64 jobs of 2^29 locktimes (2^35 tries) | 3,495 | 3,940 and 4,160 |
| legacy nonce, 2^32 tries | 3,205, 3,382, 3,304: 3,297 | 3,835, 3,869, 3,671: 3,792 |
| subset component 1, 2^30 tries | 317, 316, 322: 318 | 373, 367, 368: 369 |
| subset component 1 at 4 nonces | 287, 283, 282: 284 | 337, 334, 330: 334 |
| subset component 2, 2^31 tries | 1,068, 1,018, 990: 1,025 | 1,249, 1,286, 1,213: 1,249 |

For P2WSH, two rounds; a first round of each build is left out, since the driver compiles a new build for the card at
its first launch (2.82 billion a second for the build before them then). Measured one at a time, in the order above, against
the build before each (with up to about 5% from round to round): the schedules after the last deletion gave component
1 about 8% and component 2 about 4%; no run-time index, the nonce about 9%, P2WSH about 6% and component 2 about 7%;
the shorter round, the nonce, both components and component 1 at 4 nonces 4 to 7%; and the four-word loads, both
components about 2 to 3%. Every change keeps the reported hits exactly those Python finds (`tests/run.py`).

The CPU build finds a P2WSH spend with two positions at 58 bytes, 2^22 tries, in seconds, and a legacy spend at
D = 58 in seconds.

## The Metal build, Apple silicon

`build.sh` on an Apple silicon Mac also builds `search_metal`: the same arguments, job files and records as `search.cu`,
on the Mac's GPU. Its host code is `search.cu`'s, compiled as for the CPU build, with `metal_shim.h` in place of
`host_shim.h`: buffers in shared memory, and each launch sent to the kernel of the same name in `search.metal`. Before
a kernel's first launch the GPU's layout of its job is compared with the host's. Without Xcode the kernels are compiled
when the program starts; with Xcode, `build.sh` compiles them ahead into `search.metallib`.

It runs mode 4 (P2WSH) and two modes of the legacy lock with four components: 7, its nonce component, and 8, a subset
component with runs of consecutive ranks (64 a thread by default). Modes 5 and 6 are not ported. The kernels of modes 7
and 8 are in `four.h` and their host side in `four_host.h`, written for `search.cu` to include later. `shared.h` holds
what `search.cu` and `search.metal` share: the job layout of mode 4, the round constants and the SHA-256 round.
`qsb2/legacy_four_solver.py` writes the jobs and runs the search; `legacy spend` and `legacy demo` use `search_metal`
where it is built (`--solver PATH`, `--python`). Rates and spends on an M3: [`../docs/bench-macbook-metal.md`](../docs/bench-macbook-metal.md).
