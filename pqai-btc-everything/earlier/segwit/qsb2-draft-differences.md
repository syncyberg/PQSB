# Our SegWit and legacy locks against the QSB 2.0 draft: what is the same, what changes

The draft is "Quantum Safe Bitcoin 2.0", 30 November 2026. "Ours" is a development version of
this implementation, not kept here: the P2WSH lock with the last clamp removed, and the legacy lock with committed scalars, layout 2. Section
numbers are the draft's.

## Summary

| draft part | P2WSH, 90 or 121 commitments | legacy with committed scalars |
|---|---|---|
| 3, 3.1 framework and expected times | unchanged | needs a generalization: one committed list shared by the three repetitions, repetitions that differ |
| 4.1, 4.2 predicate | unchanged, N = 90 or 121 | now used inside each repetition: 4.1 with h = 1 |
| 4.3 ECDSA form | unchanged | unchanged, with the opening from the witness as in P2WSH |
| 4.4 relaxed predicate, Lemma 1 | unchanged | unchanged per component; p for a secret scalar is twice that for s0 = 1, 2, 3 |
| 5, 5.1 subset-dependent hashing | not used | the public s0 replaced by committed scalars; bound 3! prod (p + Delta) |
| 6.1 Script limits, 6.2 figures, Table 1 | new numbers | new numbers |
| 6.3 times, 6.4 fees | new rates; nonce in locktime and sequence | new rates; a measured spend at the real lengths |
| Appendix A | unchanged | unchanged |
| Appendix B chain bound | unchanged; the order of the lengths matters above 2^84 | not used: no digest is shared |
| Appendix C | counts change; the argument is the draft's, which never used the clamp | not used |
| Appendix D | not used | replaced: new selectors, new arguments for them, fewer separators |

## P2WSH

**What does not change.** Sections 4.1 to 4.4, Lemma 1, Appendix A and the chain bound of Appendix B hold as written:
N enters only the signer's count, theta = (N)_h prod p_D, and not the forger's. The forger still holds the same h
disclosed openings and may assign them in h! ways.

**Appendix C, the selection argument.** The draft keeps `<78> OP_MIN` on the last index, but its own paragraph
"Selection and opening checks" never uses it:

* an index fetched from below the commitments is a script number, never a 20-byte commitment, so each selection
  takes at most one commitment off the stack;
* the drops take a fixed number, N - h;
* if any selection took an item from below the commitments, one commitment is left on top after the drops, and the
  first position consumes the top four items in its checks, where a 20-byte item is neither a key nor a strict DER
  signature.

Nothing in it needs the clamp, so it reads the same with 40 drops for N = 90 (or 56 for nine positions with
N = 121). What changes is only the text and the counts:

| | draft | ours, ten positions | ours, nine positions |
|---|---|---|---|
| commitments, drops | 88, 39 OP_2DROP | 90, 40 | 121, 56 |
| selections | 10 x 5 + the clamp = 51 operations, 93 bytes | 10 x 5 = 50 | 9 x 5 = 45 |
| script | 2,165 bytes, 201 operations | 2,205 bytes, 201 | 2,861 bytes, 201 |
| witness | 51 items | 51 | 46 |
| signer, 6.2 | 2^38.232 | 2^37.886 | 2^41.221 |
| forger, Appendix B | 2^-80.195 | 2^-80.195 | 2^-84.530 |

Checked by tests, not proved: the last index scanned over 0 to 199 (ten positions) and 0 to 249 (nine), only the
honest value accepted; a forger's item planted under the witness, refused where the argument says.

**Higher levels: the order of the lengths matters for the bound.** Appendix B's second term starts with
(h)_1 Delta_1, the correction at the first position alone. At 58 bytes that is 10 x 2^-90.2 = 2^-86.9. So the
obvious 2^88 layout, 5 x 58 then 5 x 59, has the signer's 2^45.89 but a bound of only 2^-86.39. With 57 first, then
3 x 58 and 6 x 59, it is 2^-88.19. The draft's formula already says this; its table stops at 80 bits, where the term
is small. Any higher row should put the strictest length first.

**6.3 and 6.4, numbers only.**

* Rate: the draft assumes 1.65 billion lookup trials a second; the solver measured 3.62 billion on an RTX 5090. At
  that rate 2^38.23 takes about 89 s and 2^37.89 about 70 s [estimate]. Two mainnet spends of the draft's 88 exist,
  104 s with the current solver.
* Nonce: the draft's transaction carries a 32-byte nonce in an OP_RETURN output, giving at most 1,163 vB. Ours puts it
  in the locktime and the sequence number, no extra output: 1,120 vB on mainnet for the 88, 1,130 vB on regtest for
  the 90. The framework's (M, rho) does not care where rho sits, as long as it changes every digest.

**Run at real limits:** the 90-commitment layout at the 2^72 setting (3 x 58, 7 x 59), on regtest, found by the CPU
solver in 305 s, relayed and mined. Not yet at 2^80 or above.

## Legacy with committed scalars

### What the lock is, in the draft's terms

Appendix D's three repetitions (lambda = 3), each with the four checks of Section 4.4, but each repetition tests its
digest difference against a secret scalar from one committed list s_1 .. s_N (the predicate of Section 4.1, h = 1),
instead of the public s0 = 1, 2, 3 of Section 5.1. The two subset repetitions keep their own committed tables, whose
selected subset S sets the first digest through FindAndDelete, as in Section 5. Each repetition opens a different
scalar.

### Changes to the framework (Section 3, 3.1)

* **A committed vector shared by the repetitions.** The draft's KeyGen gives each repetition its own vector s_i, and
  3.1 multiplies per-repetition bounds: theta^lambda and alpha^lambda. Here the three repetitions draw from one list,
  each entry used once. The signer's chances become N p, then (N - 1) p, then (N - 2) p; the forger may put its three
  disclosed scalars in any order.
* **Repetitions that differ.** 3.1's E[T_sign] = c_s sum theta^-j assumes one theta and one cost per repetition. Here
  the transaction-only repetition has chance N p_D0 per nonce and the two tables have their own theta and cost:

      E[trials] = 1 / (P0 theta1 theta2) + 1 / (P1 theta2) + 1 / P2,
      P0 = N p_D0, P1 = (N - 1) p_D1, P2 = (N - 2) p_D2, theta_c = 1 - (1 - P_c)^m_c, m_c = C(n_c, h_c).

  The early-stopping count, a table costing theta / p, is the draft's and is kept.

### Changes to the predicate and the bound (5.1, 4.4, Appendix A)

* **p for a secret scalar.** With s0 small, the windows around +s0 and -s0 overlap: the draft's exact-length chance
  is (2n + 4 s0) / q and the upper-length one (2L + 2 s0 + 1) / q. For a secret scalar the four windows are apart
  (key generation keeps them so, Section 4.1's packing rule), so 4n / q and 4L / q: twice as much, for the signer and
  the forger alike.
* **The bound.** For one try, fix an assignment of the three disclosed scalars to the three repetitions. Lemma 1
  holds per repetition for its fixed opened entry, and the three digest pairs are independent, so the chance is at
  most prod (p_Di + Delta_Di). There are 3! assignments:

      alpha <= 3! prod_i (4 L_Di / q + Delta_Di).

  This is Section 4.4's statement for h independent pairs, with h = 3 and different lengths. It is not written in the
  draft for the legacy construction. At equal D it costs the forger's side 1 bit per repetition (the windows) and
  2.6 bits (the 3! orders): 2^114.4 at (55, 55, 55). Our settings make the transaction-only repetition one byte
  stricter: (54, 55, 55) gives 2^122.42.
* **Lemma 1, Appendix A, A.3:** unchanged, applied with the disclosed s_j in place of s0.

What the bound needs from the script, and where the draft's Appendix D argument no longer applies:

1. *Each scalar used once*, so that 3! is the right count. Our script rolls each chosen commitment out of the list.
2. *One subset per table for the forger*, exactly 7 deletions of disclosed entries: the draft argues "Seven distinct
   entries are opened" for its selector; ours needs its own argument, below.
3. *Six independent digests*, with fewer separators than the draft, below.

### Appendix D replaced

**The transaction-only repetition.** 11 operations instead of 13: `OP_3DUP OP_CHECKSIGVERIFY OP_TUCK 5 OP_PICK
OP_CHECKSIGVERIFY OP_CODESEPARATOR OP_CHECKSIGVERIFY OP_SIZE <D> OP_EQUALVERIFY OP_ROT OP_CHECKSIGVERIFY`, with
A, S, T, B on top and S left for its scalar check. The same four checks and size check as the draft; an exhaustive
search finds no shorter sequence of stack operations.

**The scalar selections (new).** `<i> OP_ROLL <bound> OP_MIN OP_ROLL <S> OP_PICK OP_HASH160 OP_EQUALVERIFY`, bound
= the commitments left minus one, run while the commitments are the top items. The argument: after the index is
taken, depths 0 to the bound hold only scalar commitments, so OP_ROLL can move nothing else; a negative index fails;
the moved commitment is consumed, so a disclosed scalar cannot be chosen twice. Like Appendix C's argument, but with
a clamp at every selection, since the items below the list are the spender's own and no cleanup step follows to
catch a wrong choice.

**The table selections (new).** Each dummy signature J_j pushed directly before its commitment C_j, and
`<i> OP_ROLL <2n+1> OP_MIN OP_DUP OP_PICK <o> OP_ROLL OP_HASH160 OP_EQUALVERIFY OP_ROLL`. The argument:

* the bound keeps both uses of the index inside the table and the items over it: the empty item and the copy of S
  for OP_CHECKMULTISIG, and the dummy signatures already moved. The build checks this region from a model of the
  stack, at every selection;
* in that region only table commitments are 20 bytes (S is 59 or 60, a dummy 9, the rest shorter), so the opening's
  hash can match only a commitment, whose opening the forger must have;
* the item moved is the one under the matched commitment: its dummy signature, or, if that entry was chosen before,
  the next commitment, which OP_CHECKMULTISIG then refuses under DERSIG because key generation draws again any table
  secret whose commitment would read as a strict DER signature (a new key-generation rule; the draft's selector does
  not need it).

So every accepted spend moves 7 distinct dummy signatures of disclosed entries out of each table.

**Digest consistency.** The draft pushes each Sigma_i as a literal before its own first separator and argues the
literals differ. Ours pushes no signature literal: the openings come from the scriptSig and only their HASH160
values are in the script. A 54- to 56-byte T and a 59- or 60-byte Sigma match no push in the script, so each
OP_CHECKMULTISIG deletes exactly its 7 dummy signatures.

**Fewer separators (new).** Layout 2 has three, where the draft has five:

| digest | starts at | deleted |
|---|---|---|
| transaction-only, z1 | the start of the script | nothing |
| transaction-only, z0 | its separator | nothing |
| table 1, z1 | the same separator | table 1's 7 dummy signatures |
| table 1, z0 | table 1's separator | nothing |
| table 2, z1 | the same separator | table 2's 7 dummy signatures |
| table 2, z0 | table 2's separator | nothing |

Two digests that start at one separator differ by the deletions, so the six preimages are distinct and the six
digests independent in the random-oracle model. No digest is shared, so the independent-pairs bound applies, not
Appendix B's. This is new reasoning; the tests check on a spend that the six digests differ and that each table's
check deletes exactly 70 bytes.

**Extra items.** As in the draft's lock, an item added under the scriptSig is never read, and the spend is accepted.
Our first layout and the 8 + 8 lock use an OP_DEPTH guard; this one does not need it, because every index is
clamped.

### Counts and numbers (6.1, 6.2, 6.4, Table 1)

| | draft, D = 55 | ours, setting 120 | draft, D = 56 | ours, setting 96 |
|---|---|---|---|---|
| D | 55, 55, 55 | 54, 55, 55 | 56, 56, 56 | 55, 56, 56 |
| scalars | public 1, 2, 3 | 176 committed | public | 326 committed |
| tables, picks | 150 and 150, 7 and 7 | 94 and 95, 7 and 7 | 150 and 150 | 43 and 44, 7 and 7 |
| operations | 13 + 94 + 94 = 201 | 11 + 18 + 86 + 86 = 201 | 201 | 201 |
| script | 9,846 bytes | 9,995 bytes | 9,846 | 9,969 |
| stack peak | 615 | 573 | 615 | 519 |
| scriptSig | 51 items | 57 items | 51 | 57 |
| theta of the tables | 0.2339, 0.2339 | 0.961, 0.969 | about 1 | 0.992, 0.997 |
| signing trials | 2^44.564 | 2^39.66 | 2^33.591 | 2^30.68 |
| forgery work | 2^120 | 2^122.42 | 2^96 | 2^98.42 |
| spend size | at most 1,479 bytes, with an OP_RETURN nonce | about 1,614 bytes measured, nonce in locktime and sequence | at most 1,482 | about 1,616 |

**Time (6.3).** The draft estimates 13 to 19 hours at D = 55 on an RTX 4090 from QSB kernel rates. A separate build
of our layout (200 scalars, tables of 86, 9,975 bytes, 201 operations, every index clamped) was signed on an RTX 5090
at (54, 55, 55) in 272.8 s, one spend; Bitcoin Core 26's consensus library accepted it, and our verifier and model
accept it here. At the rates measured for that build, setting 120 averages about 298 s [estimate].

## Reproduced from the draft exactly

Lemma 1's corrections (2^-90.197 at 58, 2^-82.304 at 59, 2^-98.098 at 57); the P2WSH bound 2^-80.195 and its two
terms 2^-80.209 and 2^-86.875; the signer's 2^38.232; the legacy 2^44.564 with theta 0.233903 and 2^120, and 2^33.591
with 2^96; Appendix C's and D's byte and operation counts. No error found in the draft's math.

One estimate in our own code was off, not the draft's: `legacy.expected_tries` counted a table as min(1/p, m) tries
instead of theta / p, which overstates each 7 + 7 subset stage at D = 55 by 13.9%. The draft uses theta / p.

## What a revised paper would need

1. **P2WSH:** drop the clamp line from Appendix C and change the counts; note that the selection paragraph already
   covers it. For rows above 80 bits, put the strictest length first.
2. **Legacy with committed scalars:**
   * a framework paragraph for a list shared by repetitions, and the signer formula above;
   * the bound 3! prod (4L/q + Delta) with its short proof: fix an assignment, Lemma 1 per repetition, independent
     pairs, union over 3! assignments;
   * arguments for the two clamped selectors and the DER rule for table commitments;
   * the digest-distinctness argument for the shared separator positions;
   * new counts, figures and an appendix with the instructions.
3. **Not proved anywhere yet:** the selection arguments, the draft's and ours, are informal: our tests change one item
   of an honest witness at a time. The bound for repeated tries is the draft's Q alpha. Machine-checked proofs of any
   of this are not in the repository.
