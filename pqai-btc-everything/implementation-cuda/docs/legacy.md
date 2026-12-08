# The legacy lock

The legacy lock has four components, for a bare legacy output, at seven levels from 2^92 to 2^140 of classical forgery
work. Both of its transactions are nonstandard, so the funding and the spend go to a miner directly. Code:
`qsb2/legacy_four.py`. Two earlier designs with three components are described at the end, for reference.

## The levels

| level | D | openings | list K | scalars | script | signing trials: nonce, then the three subset searches | RTX 5090 | MacBook M3, Python |
|---|---|---|---|---|---|---|---|---|
| 92 | 57, 57, 57, 57 | 4, 4, 4 | 206 | 30, 37, 40, 43 | 9,987 bytes, 199 ops | 2^19.80 = 2^18.10, 2^17.80, 2^17.68, 2^17.58 | under a second | under a second |
| 100 | 56, 57, 57, 57 | 4, 4, 4 | 206 | 30, 37, 40, 43 | 9,987 bytes, 199 ops | 2^26.11 = 2^26.10, 2^17.80, 2^17.68, 2^17.58 | under a second | 37 s |
| 108 | 56, 56, 57, 57 | 4, 4, 4 | 206 | 30, 37, 40, 43 | 9,987 bytes, 199 ops | 2^27.25 = 2^26.59, 2^25.80, 2^17.68, 2^17.58 | under a second | 94 s |
| 116 | 56, 56, 56, 57 | 4, 4, 4 | 206 | 30, 37, 40, 43 | 9,987 bytes, 199 ops | 2^28.05 = 2^27.07, 2^26.28, 2^25.68, 2^17.58 | under a second | 3 min |
| 124 | 56, 56, 56, 56 | 4, 4, 4 | 206 | 30, 37, 40, 43 | 9,987 bytes, 199 ops | 2^28.71 = 2^27.57, 2^26.78, 2^26.18, 2^25.58 | under a second | 5 min |
| 132 | 55, 56, 56, 56 | 4, 4, 4 | 222 | 48, 26, 26, 27 | 10,000 bytes, 199 ops | 2^35.15 = 2^35.14, 2^27.50, 2^26.92, 2^26.25 | 11 s | 5.4 hours |
| 140 | 56, 56, 55, 55 | 3, 4, 5 | 230 | 28, 29, 30, 28 | 9,995 bytes, 198 ops | 2^41.27 = 2^41.18, 2^35.89, 2^36.42, 2^34.20 | 17 min | 16 days |

The level is the classical forgery work: a forger with the openings of one spend passes one try with chance at most
prod over the four components of (p_D + Delta_D), 2^-124.00 at level 124. `python3 -m qsb2 count` prints the table.

**The times are estimates**: the expected tries at measured rates. The RTX 5090 column takes the rates of the
solver's modes 7 and 8 measured at level 124 on that card (below): 3.77 billion nonce tries a second, and 516, 505 and
502 million subset tries a second for components 1, 2 and 3. It leaves out starting the solver and writing its jobs;
the spends found on regtest (below) took longer at levels 124 and 140 for that reason. The M3 column is the Python
search on 8 cores: one process here does about 362,000 nonce tries and 245,000 subset tries a second, and 8 cores of
an M3 are taken as 5.5 times one; expect a factor of two either way. `qsb2/estimates.py` holds the rates.

## How it works

Four components, each with one position and its own vector of secret scalars, committed in the script as SHA1(Sigma)
with Sigma = (r, s) and type ALL. Each runs the four checks of the P2WSH lock with its opening and a short signature T
of exactly D bytes.

* **Component 0** opens one of its N_0 scalars. The signer varies the nonce of the transaction, the sequence number
  and the locktime, until some scalar of the vector lets T be short.
* **Components 1, 2 and 3** each open one of their own scalars and t_i entries of one list of K auxiliary secrets.
  Each list entry is a nine-byte dummy signature J_e pushed directly before its commitment C_e = HASH160(SHA256(x_e)).
  OP_CHECKMULTISIG checks the component's opening, its t_i dummy signatures and T, and deletes every signature it
  checks from the script it hashes. So the entries chosen set the component's first digest: C(K, t_i) choices at one
  nonce, searched without disturbing the components already solved.
* **One list, three openings.** Component 1 opens x_e (OP_SHA256 OP_HASH160), component 2 opens SHA256(x_e)
  (OP_HASH160), component 3 opens SHA256(SHA256(x_e)) (OP_RIPEMD160). A selected entry's dummy signature is consumed.
  So a later component can hash an earlier opening forward but cannot select that entry again, and an earlier
  component cannot use a later opening without inverting SHA-256. After a spend, each component has one subset.
* **Separate scalar vectors.** A forger cannot move a revealed scalar to another component, so the bound has no factor
  for assignments.

**Why four components.** The forgery bound multiplies over the components, and the signer's work adds up. Four
factors of about 2^-31 reach 124 bits, so each component needs about 2^26 tries. Each subset search draws from
C(206, 4), about 2^26 subsets, so it finds a passing one at about 71% of the nonces that reach it; the expected
tries include the restarts.

**The digests.**

| script code | checks |
|---|---|
| W, the whole script | the co-signature; (Sigma_0, A_0) and (T_0, B_0) |
| V, after the first separator | (T_0, A_0) and (Sigma_0, B_0) |
| V with component i's t_i dummy signatures deleted | (Sigma_i, A_i) and (T_i, B_i) in OP_CHECKMULTISIG |
| Y_i, after component i's own separator | (Sigma_i, B_i) and (T_i, A_i) |

All three OP_CHECKMULTISIGs run before the last three separators, so every component's first digest holds the whole
list. The eight digests of a spend are distinct.

**The selections.** A scalar selection is clamped: `<i> OP_ROLL <c> OP_MIN OP_ROLL <b> OP_PICK OP_SHA1 OP_EQUALVERIFY`.
A list selection is not: `<i> OP_ROLL OP_DUP OP_PICK <o> OP_ROLL <hash> OP_EQUALVERIFY OP_ROLL`, seven operations,
eight in component 1. The script opens with `OP_DEPTH <57> OP_EQUALVERIFY`, which fixes the number of scriptSig items.
Each component leaves its checked signature, keys and T in place, and these items bound what a list index can reach:
an index that reaches past the list names a checked signature or key, whose neighbour is no 20-byte commitment, or it
ends the selection with a key handed to OP_CHECKMULTISIG as a signature. So every accepted execution selects genuine,
distinct list entries. That is an argument, tried by the tests below, not a machine-checked proof.

**A co-signature.** The script also checks an ordinary ECDSA signature under a fresh key, first. It holds against a
classical attacker as any Bitcoin key does.

## The script

Built from a model of the stack, which reads every depth: `python3 -c "from qsb2 import legacy_four as f; print(f.Lock.level(124).consts)"`.
The depths equal their closed forms, which `tests/run.py` checks: with U = 2K + sum N_i, G_i the entries taken before
component i, and H_i = U + 2 + 3(i - 1) - G_i, the scalar fetches are a_i = H_i + 3t_i + 4 and b_i = H_i + 3t_i + 3, the
clamp c_i = 2K + sum_(j <= i) N_j - G_i - (i - 1), the list index fetches H_i + t_i - j, the opening fetches
H_i + 2t_i + 1 - 2j, and the late rolls U - 11 and U - 10.

* Operations: 21 + sum over the three subset components of (22 + 9 t_i) + t_1: 199 for (4, 4, 4), 198 for (3, 4, 5).
* Bytes: 447 + t_1 + 31 K + 21 sum N_i: 9,987 at level 124.
* The scriptSig: 57 items, about 1,670 bytes. The stack peaks at 617 items.

## Signing

`legacy spend` and `legacy demo` search with the solver in `solver/` when one is built (`--solver PATH` names one),
else, or with `--python`, in Python on every core. Both search the same way: the nonce first, against component 0's
sorted scalars, then the three subset searches in turn, each against its own vector. When a subset search runs out of
subsets, the next nonce. The
expected tries, with p_i = N_i (p_(D_i) - p_(D_i - 1)), m_i = C(K - G_i, t_i) and theta_i = 1 - (1 - p_i)^(m_i):
Q_0 = 1 / (p_0 theta_1 theta_2 theta_3) nonce tries, and Q_i = 1 / (p_i theta_(i+1) .. theta_3) subset tries. A later
component can try a subset an earlier one rejected, which the count ignores; a bound for that, worked out for these
settings, is a factor below 1.0001 [not recomputed here].

**The GPU search.** `qsb2/legacy_four_solver.py` writes the jobs; `solver/search.cu` runs them (`solver/README.md`).

* *Mode 7, component 0.* A try is a sequence number at one locktime. Both digests take it, z1 over the whole script
  and z0 after the first separator, and each preimage is cut so that a try hashes only its end.
* *Mode 8, components 1, 2 and 3.* A try is a subset of t_i of the K - G_i free list entries, by its rank in
  lexicographic order of their positions in the script. z1 hashes the script code after the first separator with
  those dummy-signature pushes deleted; z0, after the component's own separator, is fixed for the transaction. A try
  hashes from the block of its first deleted push to the end; a thread tries 8 consecutive ranks and hashes each from
  its first deletion that differs from the rank before, so mostly from its last. The list lies near the end of the
  script, and the blocks after the last deletion are the same for every subset: their schedules are made once.
* *The test.* d = 2 (z0 - z1), looked up among the component's signed scalars, sorted: only the two neighbours of
  n - d can give T of exactly D bytes. A hit names the scalar and its sign, and Python checks it again.
* *Restarts, in few runs.* Component 0 finds as many nonces in one run as a spend is expected to need (at most 256,
  and while their tries stay under 2 x 10^10): 3 at level 124, 1 at 132, 256 at 140. Component 1 then runs over all of
  them in one run, in order, up to its first hit. At level 140 a nonce passes component 1 with chance 0.0266 only, so
  this saves starting the solver about 30,000 times a spend.

**Rates on one RTX 5090. [measured]** The GPU build of the legacy search (`solver/build.sh`, CUDA 12.9), over fixed
tries at one transaction (`legacy_four_solver.rates`): every rank of a component, as often as it takes; two rounds
after a warm-up, which agreed within 3%.

| sizes | nonce tries a second | component 1 | component 2 | component 3 |
|---|---|---|---|---|
| level 124: t = 4, 4, 4; K = 206; N = 30, 37, 40, 43 | 3.77 billion | 516 million | 505 million | 502 million |
| level 140: t = 3, 4, 5; K = 230; N = 28, 29, 30, 28 | 4.30 billion | 385 million | 471 million | 437 million |

At level 140 a run of component 1 covers only C(230, 3) = 2,001,460 subsets, so starting each job weighs more.

**Spends at the real lengths on regtest. [run]** `legacy demo --level 124 --D 56 56 56 56` and `--level 132 --D 55 56
56 56`, three times each, with that GPU build on one RTX 5090 and Bitcoin Core 28.1, on 2 December 2026.
Each spend was found by the solver, checked in Python, accepted by the model and by Bitcoin Core's consensus library,
refused by both with one satoshi less, and mined with generateblock. The mempool refuses both transactions as
nonstandard, as expected. The search time is the solver's own count: its kernel loop, up to the end of the batch
with the hit, over every run of a spend. "In all" adds starting the solver, about 0.25 s a run (CUDA's set-up in each new
process; a run of the CPU build starts in under 0.01 s), four to seven runs a spend at level 124, and Python writing
the jobs and checking every hit, about 0.13 s. The tries run up to each hit; "nonces" counts those that passed
component 0 and were tried further.

| level | search, in the solver | in all | nonce tries | subset tries, components 1, 2, 3 | all tries | nonces | spend | txid |
|---|---|---|---|---|---|---|---|---|
| 124 | 0.6 s | 2.1 s | 232,484,617 | 66,101,808, 71,669,496, 265,091 | 2^28.46 | 2 | 1,748 bytes | `9c1b91d663a85b14...` |
| 124 | 0.4 s | 1.4 s | 143,757,542 | 26,192,294, 29,482,329, 36,356,587 | 2^27.81 | 1 | 1,744 bytes | `8252e75f51829014...` |
| 124 | 2.5 s | 7.2 s | 766,063,229 | 275,038,764, 328,458,796, 144,068,732 | 2^30.50 | 7 | 1,743 bytes | `2c2d625a7bb36b7a...` |
| 132 | 19.5 s | 27.6 s | 76,021,543,098 | 273,570,472, 284,906,772, 50,815,727 | 2^36.16 | 5 | 1,745 bytes | `648c607e6ab94f6d...` |
| 132 | 7.6 s | 10.9 s | 29,756,186,037 | 42,238,051, 147,286,061, 45,358,492 | 2^34.80 | 2 | 1,748 bytes | `62655f56d6ec9e7e...` |
| 132 | 10.7 s | 16.7 s | 38,411,926,069 | 340,004,578, 31,451,774, 232,303,262 | 2^35.18 | 5 | 1,745 bytes | `f16f48a9571870f3...` |

Thirty more spends at level 124, the same way on the same day: all found, accepted by the model and the library,
refused with one satoshi less, and mined. The search in the solver took 0.76 s on average (median 0.60 s, 0.4 to
2.2 s), 2.36 s in all; 2^28.78 tries on average, and 2.23 nonces.

Expected: 2^28.71 tries at level 124 and 2^35.15 at 132, about 0.5 s and 11 s at the rates above. At level 132 most of
the search is the nonce search, as expected. Level 140 was not spent: its expected 17 minutes a spend was stopped.

**Checked. [run]**

* `tests/run.py`:
  * the settings 124, 132 and 140: their bytes, operations, signing trials and forgery work;
  * every depth the model of the stack gives equals its closed form above;
  * a spend at D = 58 found in Python, accepted by the model and by Bitcoin Core's consensus library: 57 items, a peak
    stack of 617; the eight digests distinct;
  * the list selections without a clamp: for the first and the last selector of each component, about 160 index values,
    every value from just under the first retained signature to past the scriptSig items, a sample across the list, and
    values far out: only the honest index is accepted;
  * each scalar selection: of about 35 indices, past the clamp included, only the honest one is accepted;
  * openings moved between components, at the index of the entry they open and around it: component 2 or 3 with an
    entry of component 1, hashed forward; component 3 with an entry of component 2; component 1 or 2 with an entry of a
    later component, opened by what the spend showed: all refused;
  * component 2 given component 1's scalar: no scalar index is accepted;
  * one scriptSig item more or fewer, a wrong co-signature, one satoshi less: refused;
  * the solver's modes 7 and 8, the CPU and the GPU build, at D = 59 for the sizes of levels 124 and 140 (t = 4, 4, 4
    and 3, 4, 5): over 4,096 sequence numbers and three ranges of 1,024 ranks of each component, with runs of 1, 7 and
    16 ranks a thread, the hits, with their scalars and signs, are exactly those Python finds; and the first hit of each
    is the first find of the Python search's own functions;
  * spends at D = 58 found by the solver for the sizes of levels 124 and 140: accepted by the model and the consensus
    library, refused with one satoshi less.
* On regtest with Bitcoin Core 28.1, `legacy demo --level 124 --D 58` with the solver and with `--python`, and with the
  solver the spends at the real lengths above. Before the solver, `legacy demo --level 124 --D 56`, the
  124-bit setting at its real lengths: found in Python in 97.4 s on 4 cores (31,864,817 nonce tries and 974,136,
  31,201,673 and 28,869,042 subset tries; 2^26.5 against 2^28.7 expected), a spend of 1,744 bytes accepted by the
  model and the library, refused with one satoshi less, and mined with generateblock. The mempool refuses both
  transactions as nonstandard.

**Not done.**

* A spend at level 140's real lengths: the search was started on regtest and stopped before it finished.
* Several nonces in one subset try, as the earlier design's search does: here every subset search runs at one nonce.
* One hash for components 1, 2 and 3 at once: with equal t_i they hash the same script copy for a subset, so one
  digest could be tested against all three vectors. Not written.
* A machine-checked proof of the selections and of the bound.
* A search for the best settings at each level: the levels below 124 keep the sizes of 124 and only lengthen T.

## Earlier designs

Two designs with three components came before this lock: two tables, and one shared table. Both reach less forgery
work for more signing work. Their code stays (`qsb2/legacy_scalars.py`, `qsb2/legacy_shared.py`), and
`legacy new --shared --level 138` builds the second.

### Three components, two tables: the levels

Lock with committed scalars, 7 and 7 openings, every index clamped. Each row is the setting with the least expected
signing time whose forgery bound is at least the level, within 10,000 bytes and 201 operations.

| level | D | scalars | tables | script | signing trials: nonce, subsets | forgery work | RTX 5090 | MacBook M3, Python |
|---|---|---|---|---|---|---|---|---|
| 98 | 55, 56, 56 | 326 | 43, 44 | 9,969 bytes | 2^30.67, 2^22.67, 2^22.67 | 2^98.42 | under a second | 14 min |
| 106 | 55, 56, 55 | 272 | 41, 83 | 9,989 bytes | 2^31.21, 2^23.13, 2^30.93 | 2^106.42 | 4 s | 38 min |
| 114 | 55, 55, 55 | 210 | 75, 91 | 9,996 bytes | 2^32.28, 2^31.37, 2^31.31 | 2^114.42 | 13 s | 1.8 hours |
| 122 | 54, 55, 55 | 176 | 94, 95 | 9,995 bytes | 2^39.65, 2^31.60, 2^31.56 | 2^122.42 | 4 min | 5 days |
| 130 | 54, 55, 54 | 108 | 87, 148 | 9,986 bytes | 2^43.27, 2^34.72, 2^40.28 | 2^130.42 | 84 min | 69 days |

Every script has 201 operations. `python3 -m qsb2 count` prints the table.

**The times are estimates.** They are the expected tries at rates measured before; `qsb2/estimates.py` names each
rate. The RTX 5090 column for the levels assumes a GPU search like the one measured for a separate build of the same
parts (below). That search is not in `solver/` yet: `legacy spend` searches the lock with committed scalars in Python.
The M3 column is that Python search on 8 cores, taken as 5.5 times one core here. It is loose: expect a factor of two
either way.

### Three components, two tables: the idea

Three components, run in this order: a transaction-only component and two subset components. Each opens one of N
secret scalars s_1 .. s_N, committed in the script as C_j = HASH160(Sigma_j) with Sigma_j = (r, s_j), as in the P2WSH
lock. No scalar is opened twice. Each component runs the four checks of the P2WSH lock with its opening and a short
signature T of exactly D bytes.

* **The transaction-only component.** Two digests of the spend. The signer varies a nonce of the transaction until
  some scalar lets T be short.
* **Two subset components.** Each has a table of its own secrets u: commitments to 32-byte openings, each with a
  public dummy signature of nine bytes. The witness opens 7 entries. OP_CHECKMULTISIG checks the component's opening,
  the 7 matching dummy signatures and T, and the legacy digest deletes every signature it checks from the script it
  hashes. So the subset chosen sets the component's first digest, and a table of n entries gives C(n, 7) digests at
  one nonce. Two ordinary checks after a separator use the second digest, which the subset does not change.

```sh
python3 -m qsb2 legacy new lock.json --level 122     # then fundtx and spend, see Spending
python3 -m qsb2 legacy demo --level 122 --D 58       # funded, spent and mined on regtest, at a low-work length
```

**The signer.** Each digest is tested against every scalar left, by a sorted lookup. The chance is N p for a nonce,
then (N - 1) p and (N - 2) p for a subset, with p the chance of one scalar at exactly D bytes.

**A forger with the openings of one spend.** It has one subset in each table and three scalars, which it may assign to
the three components in 3! ways. The three pairs of digests are independent, so the bound for independent pairs gives
alpha <= 3! prod (p_D + Delta_D). An attacker who has seen a spend can only vary the transaction.

### Three components, two tables: the script

1. *The transaction-only component.* A, S, T, B lie on top of the scriptSig, and S is the opening. `OP_3DUP
   OP_CHECKSIGVERIFY OP_TUCK 5 OP_PICK OP_CHECKSIGVERIFY OP_CODESEPARATOR OP_CHECKSIGVERIFY OP_SIZE <D>
   OP_EQUALVERIFY OP_ROT OP_CHECKSIGVERIFY` checks (T, B) and (S, A) at z1, the digest over the whole script, and
   (S, B) and (T, A) at z0, the digest after the separator. S is left for its selection. 11 operations.
2. *The scalars.* The N commitments, then three selections of `<i> OP_ROLL <bound> OP_MIN OP_ROLL <S> OP_PICK
   OP_HASH160 OP_EQUALVERIFY`, with OP_ROLL instead of OP_PICK for the first opening. The bound is the number of
   commitments left, minus one. 18 operations.
3. *Each subset component.* It has no separator of its own. Its first digest z1 begins at the separator before it,
   with its own dummy signatures deleted. That separator is the transaction-only component's for the first subset
   component, and the first subset component's second one for the second. Then come the table, each J_j pushed
   directly before C_j; P selections of `<i> OP_ROLL <2n+1> OP_MIN OP_DUP OP_PICK <o> OP_ROLL OP_HASH160
   OP_EQUALVERIFY OP_ROLL`; the size of T; OP_CHECKMULTISIG with P + 2 signatures and keys; a separator; and (S, B)
   and (T, A) at z0. 16 + 10 P operations.

With 7 and 7 openings that is 11 + 18 + 86 + 86 = 201 operations.

The six digests of a spend stay distinct. Two begin at each separator, and of two that begin at the same one, one has
dummy signatures deleted and the other does not. `tests/run.py` checks that on a spend.

Every selection has an OP_MIN. So an index can name only a commitment of the scalars left, or an item of its own
table or over it: the empty item, the copy of the opening that OP_CHECKMULTISIG takes, and the dummy signatures
already moved. It never names an item of the scriptSig. The build reads every depth from a model of the stack,
checks what each bound lets an index reach, and checks that the bytes do not depend on which entries are chosen. Key
generation draws a table secret again while its commitment would read as a strict DER signature. An index that names
a commitment twice hands OP_CHECKMULTISIG a commitment, and DERSIG refuses one that is not strict DER.
`python3 -c "from qsb2 import legacy_scalars as l; print(l.Lock.level(122).listing())"` prints the script with its
parts and the running count of operations.

**The fewest stack operations. [run]** `python3 tools/stack_search.py` searches every sequence of stack opcodes over
a model of each part: DUP, DROP, NIP, OVER, SWAP, ROT, TUCK, 2DUP, 3DUP, 2OVER, 2SWAP, 2ROT, 2DROP, PICK, ROLL and
the alt stack. The search is breadth-first, so the first sequence found is a shortest one within the model.

| part | stack operations, fewest | operations in all | in the script |
|---|---|---|---|
| the transaction-only component's checks, S kept for its selection | 4: 3DUP, TUCK, PICK, ROT | 11 | 11 |
| the same, S not kept | 4 | 11 | |
| one opening of a table, clamped | | 8 | 8 |
| one scalar selection | | 6 | 6 |
| the end of a subset component: copies of S, T, A, B for OP_CHECKMULTISIG and (S, B), (T, A) at z0 | none with 5 or fewer; 6 and 7 not searched to the end | | 8 |

The searches are over models of the parts, not proofs about every script. The model of the end of a subset
component, for one, keeps the openings and the dummy keys as blocks in place. The saving that brings 7 + 7 to 201
operations is not a stack operation: the subset components need no separator at their start.

**A spend at the real lengths. [run on an RTX 5090 on another machine; checked here]** A separate build of the same
parts, every index clamped, at D = (54, 55, 55) with 200 scalars and tables of 86 and 86 (9,975 bytes, 201
operations), was signed on an RTX 5090 in 272.8 s, one nonce at a time. It took 2^39.61 nonce tries and 2^32.85 and
2^30.68 subset tries, one table search included that found no subset. Bitcoin Core 26's consensus library accepted
it there. Here, from the transaction and the script in `tests/data/legacy-scalars-5090-spend.json`: `verifier/`
accepts it and refuses it with one satoshi less, and the model accepts it, T of 54, 55 and 55 bytes. One spend says
little about a mean.

**Time to sign. [estimate: the expected tries at the rates measured for that build]** That build did 3.03 to 3.89
billion nonce tries a second with the lookup among the scalars, and 374 million and 614 million subset tries a
second. The table above takes 3.8 billion. Level 122 then takes about 4 minutes on average, almost all of it the nonce
search; at 3.03 billion, about 5 minutes. Searching the first table at several nonces at once was not tried.

**Checked. [run]**

* `tests/run.py`:
  * the five levels' bytes, operations and figures;
  * the spend at the real lengths above, from its data: the model and the consensus library;
  * the sorted lookup gives the same scalar as a brute-force test on 3,000 digests;
  * a spend of level 122 at D = 58 found in Python, accepted by the model and by Bitcoin Core's consensus library:
    57 items, a peak stack of 573;
  * in each subset component FindAndDelete removes exactly its 7 dummy signatures, and the six digests differ;
  * for each of the three scalar selections and the first selection of each table, of 28 index values including
    values past the bound, only the honest one is accepted;
  * the first component's opening given again in the second is refused at every index;
  * one table entry named twice is refused by the model and the library;
  * one item fewer is refused;
  * one item added under the scriptSig is never read and is accepted. A legacy scriptSig can be changed this way in
    transit, which changes the txid and not the payment;
  * one satoshi less is refused.
* On regtest with Bitcoin Core 28.1, `legacy demo --level 122 --D 58` and `legacy demo --level 98 --D 57 56 56`, both
  tables of the second at their real length: funded, found in Python, accepted by the model and the library, refused
  with one satoshi less, and mined with generateblock. The mempool refuses both transactions as nonstandard.

**Not done.**

* The GPU search. The solver's legacy modes 5 and 6 need the sorted lookup that mode 4 has, and jobs for this lock's
  tables, whose dummy signatures lie between the commitments. Until then `legacy spend` searches it in
  Python, so levels 122 and 130 at their real limits are out of reach here.
* A proof. The bound applies the rule for independent pairs to this layout; it is not a proof of this script.

### Three components, one shared table

Not a level yet. Code: `qsb2/legacy_shared.py`.

The lock above gives each subset component a table of its own. Here both draw from one table, so each chooses among
about C(n, 7) subsets instead of C(n / 2, 7). A table of n entries then does the work of two larger ones, and the
bytes it saves go to more scalars, which shortens the nonce search.

**The layout.** Both subset components run their OP_CHECKMULTISIG after the table and before a separator of their
own. So the first digest of each begins at the transaction-only component's separator and holds the whole table,
with only that component's 7 dummy signatures deleted. A separator after the two OP_CHECKMULTISIGs starts the first
component's second digest, and one more starts the second's. The operations and the bytes are those of two tables:
201 operations.

**Two openings of one commitment.** Since HASH160(x) = RIPEMD160(SHA256(x)), the first component opens its entries with
x and OP_HASH160, and the second with SHA256(x) and OP_RIPEMD160, which costs the same one operation. A spend shows x
for the first component's entries and SHA256(x) for the second's. The first component needs x, which a forger has
for the first component's own entries alone. The second needs SHA256(x), which a forger can also compute for the
first component's entries, but the first component took those entries' dummy signatures out of the table. Naming
such an entry again hands OP_CHECKMULTISIG a commitment, and key generation screens every commitment so that none
reads as a strict DER signature. So each component has one subset, as with two tables, and the bound stays
alpha <= 3! prod (p_D + Delta_D). That is an argument, checked by the tests below, not a proof.

```sh
python3 -m qsb2 legacy new lock.json --shared --level 138
python3 -m qsb2 legacy demo --shared --level 122 --D 58
```

**The candidates. [built; times are estimates]** For each level, the setting with the least expected time on an RTX
5090, found by a search over the lengths, the scalars and the table size, within 10,000 bytes and 201 operations, and
then built. Both subset searches are taken at 374 million tries a second, since both now hash from the same separator
over the whole table; the M3 column is the Python search, as above.

| level | D | scalars | table | script | signing trials: nonce, subsets | theta | forgery work | RTX 5090 | MacBook M3, Python | two tables, RTX 5090 |
|---|---|---|---|---|---|---|---|---|---|---|
| 98 | 55, 56, 56 | 382 | 49 | 9,967 bytes | 2^30.44, 2^22.44, 2^22.44 | 1.000, 0.991 | 2^98.42 | under a second | 12 min | under a second |
| 106 | 55, 55, 56 | 340 | 78 | 9,998 bytes | 2^30.91, 2^30.60, 2^22.60 | 0.803, 1.000 | 2^106.42 | 5 s | 43 min | 4 s |
| 114 | 55, 55, 55 | 316 | 94 | 9,990 bytes | 2^30.76, 2^30.76, 2^30.71 | 0.997, 0.964 | 2^114.42 | 10 s | 72 min | 13 s |
| 122 | 54, 55, 55 | 312 | 97 | 9,999 bytes | 2^38.74, 2^30.75, 2^30.73 | 0.999, 0.985 | 2^122.42 | 2 min | 64 hours | 4 min |
| 130 | 54, 54, 55 | 232 | 151 | 9,993 bytes | 2^40.48, 2^39.15, 2^31.16 | 0.396, 1.000 | 2^130.42 | 34 min | 16 days | 84 min |
| 138 | 54, 54, 54 | 176 | 189 | 9,995 bytes | 2^40.17, 2^39.95, 2^39.56 | 0.849, 0.763 | 2^138.42 | 89 min | 28 days | 75 hours |

The gain grows with the level: about 2x at 122, 2.5x at 130, and at 138 bits about 50x, where two tables of this size
rarely both have a passing subset. At 106 it is slightly slower, because the second subset search is taken at the
slower rate.

**Checked. [run]**

* `tests/run.py`, on a lock of 176 scalars and a table of 189 entries at D = 58, 9,995 bytes and 201 operations:
  * a spend found in Python, accepted by the model and by Bitcoin Core's consensus library, two disjoint subsets;
  * the six digests are distinct;
  * for the first opening of each component, only the honest index is accepted, past the bound included;
  * the first component given an entry of the second, opened by its SHA256(x), at that entry's index: refused;
  * the second component given an entry of the first, opened by SHA256(x): refused at every one of the seven
    entries. At the index of that entry's commitment the opening passes, unless the clamp keeps the index above it,
    and the run stops later, refused by the model and the consensus library;
  * the two subsets exchanged with their openings: refused; one satoshi less: refused.
* On regtest with Bitcoin Core 28.1: `legacy demo --shared --level 122 --D 58`, and `legacy demo --shared --level 98
  --D 57 56 56` with both subset searches at their real length (2,951,046 tries in 8.4 s on 4 cores): funded, found
  in Python, accepted by the model and the library, refused with one satoshi less, and mined with generateblock.

**Not done.** A GPU search; the rate of the second subset search, measured; and a proof that no other use of the
two openings helps a forger.

## Spending

Both transactions are nonstandard. The funding output is the whole script as a bare scriptPubKey: about 10,000 bytes,
so about 40,000 sats at 4 sat/vB before the rest of the funding transaction. The spend, about 1,750 bytes, uses
OP_CODESEPARATOR and FindAndDelete in a legacy script. Both go to a miner that takes nonstandard transactions. At
least about 4 sat/vB is what such a miner asked on 1 December 2026.

```sh
python3 -m qsb2 legacy new lock.json --level 124
python3 -m qsb2 legacy fundtx lock.json --input TXID:VOUT --input-sats S --value V --change ADDRESS --fee F > fund.unsigned.hex
bitcoin-cli signrawtransactionwithwallet $(cat fund.unsigned.hex)          # save the signed hex as fund.hex
python3 -m qsb2 legacy spend lock.json --funding fund.hex --to ADDRESS --fee F
```

The spend is checked by the model and by Bitcoin Core's consensus library before it is written to
`lock.spend.hex`. The nonce is the sequence number and the locktime; the spend has one output.

**Without a node.** An ordinary wallet cannot pay a bare script, so the funding can come from a key of an ordinary
P2WPKH output that the signer holds: fund that address from any wallet, then sign the funding here.

```sh
python3 -m qsb2 legacy fundtx lock.json --input TXID:VOUT --input-sats S --value V --change ADDRESS --fee F \
    --key key.json --prev prev.hex > fund.hex           # key.json: {"network", "key"}, mode 600; prev.hex: the paying transaction
```

`--prev` checks that the output pays this key exactly S sats and runs the consensus library on the signed input.
