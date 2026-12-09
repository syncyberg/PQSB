# PQSB Improve

Independent proof extensions and validation tools for
[EspressoSystems/PQSB](https://github.com/EspressoSystems/PQSB).
The original PQSB paper, implementations, benchmarks, and two Lean formalizations
are upstream work. They are included only through the Git submodule
[`upstream/PQSB`](upstream/PQSB), pinned to
`3580b122962cca4089b92ae11cbd0ab1791682c5`.

## Current milestone: P38

P38 closes the public guarded reduction inside the original classical ideal-table
soundness theorem. [`GuardedSoundness.original_bound`](lean/PQSBImprove/Security/GuardedSoundness.lean)
proves a complete numerical bound for the same accepted-and-fresh event, reducing
the verification suffix from 80068 to 102 queries in the raw coupling and causal
exception terms. Other exposure and retained-counting budgets stay unchanged.
The new bound is proved no larger than the previous bound.

The milestone also proves finite solver report-scheduling and fixed-batch overflow
bounds, connects both generated setup checks to one abort charge, and models the
actual public funding-output hash query. It does **not** claim full native protocol
verification or quantum security. The probability endpoint still uses a fixed
supplied UTXO snapshot; dynamic funded-output integration remains open.
See the [P38 proof scope](lean/README.md#p38-original-game-guarded-soundness-and-solver-accounting)
and [reproducible verification record](verification/p38.json).

## Repository boundaries

| Path | Contents and provenance |
| --- | --- |
| `upstream/PQSB/` | Unmodified upstream repository, pinned by the parent Git tree |
| `lean/` | Our independent `PQSBImprove` Lean package, depending on both upstream Lean projects by local path |
| `patches/` | Our proposed implementation changes, stored as patches against the pinned upstream commit |
| `tests/` | Our regression and Bitcoin Core differential checks |
| `scripts/p0/` | Our reproduction, axiom-audit, source-certificate, and publication checks |
| `verification/` | Portable verification results and source provenance, separated by milestone |

The upstream paper is at
[`upstream/PQSB/Paper/introspection-pqsb.pdf`](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/Paper/introspection-pqsb.pdf).
The original Lean projects are
[`upstream/PQSB/pqsb-lean`](https://github.com/EspressoSystems/PQSB/tree/3580b122962cca4089b92ae11cbd0ab1791682c5/pqsb-lean) and
[`upstream/PQSB/Paper/introspection-lean`](https://github.com/EspressoSystems/PQSB/tree/3580b122962cca4089b92ae11cbd0ab1791682c5/Paper/introspection-lean).
Their history, authorship, and license remain with the upstream repository.
See its [license and exclusions](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/LICENSE); this repository does not
relicense upstream material. No new paper has been written in this project.

All project-authored plans and documentation must be written entirely in English,
including local development plans, research notes, reviews, progress records,
and public documentation. Private notes remain excluded from the public Git tree.

## How our work uses upstream

Upstream supplies the construction, executable implementation, mathematical pool
model, and abstract security framework. Our work adds reference-model refinements,
a classical ideal-table soundness composition and regression evidence on top of
that fixed baseline. Reproducing an
upstream theorem is a validation result, not a theorem authored by this project.

```mermaid
flowchart TD
    U["Pinned upstream PQSB submodule"]
    U --> L["Upstream PQSB Lean pool model"]
    U --> G["Upstream Python script generator"]
    U --> I["Upstream Python interpreter"]
    U --> S["Upstream Introspection security framework"]
    L --> P["Our independent PQSBImprove proofs"]
    G --> B["Extracted symbolic templates"]
    B -. "external source check" .-> M["Our source-shaped generator model"]
    M -->|"universal payload refinement"| P
    I --> T["Our patch in a temporary test workspace"]
    T --> C["Differential checks against Bitcoin Core"]
    S -->|"literal HashChain definitions"| P
    P --> Q["P32/P38: original classical ideal-table bound"]
```

There are three different integration mechanisms:

1. **Lean dependency.** [`lean/lakefile.toml`](lean/lakefile.toml) loads upstream
   `pqsb` directly from the submodule. Our `PQSBImprove.Selection` modules import
   `PQSB.MultiPins113` and prove that successful execution in our opcode semantics
   yields the same selected commitments in upstream `PQSB.tagPoolRunDepth`.
   The complete-script theorem additionally binds those commitments to the actual
   gate openings and original tag inputs.
   P4 imports upstream `PQSB.DER` to connect canonical integer payloads to
   `derLen` and the short-signature pair set `pairsD`.
   P5 derives upstream `PQSB.ECV` from explicit ECDSA operations and our BIP143
   message construction, and supplies a checked proof of upstream `secpQ.Prime`.
   P6 instantiates this backend with concrete secp256k1 points and key decoding,
   proving coordinate-field primality, generator order, and full group cardinality.
   P8 also imports `introspection` from its pinned submodule path and connects
   the actual eleven-component payload to the literal upstream HashChain verifier
   and value-derivability relation. This is an independent extension package, not
   a patch to upstream Lean files.
2. **Source correspondence.** [`check_source.py`](scripts/p0/check_source.py)
   compares generated bytes to the fixture certified in our Lean package. It uses
   a dummy commitment/key fixture at each of levels 64, 72, 80, and 88.
   [`segwit.py`](tests/segwit.py) additionally compares 64 complete scripts, with
   varied commitments and keys, to our Lean encoder. These external checks do not
   prove the Python generator or Bitcoin Core's byte parser correct. P8 adds
   `Generator.script_eq_fullBytes`, a universal theorem for an independently
   defined source-shaped generator and arbitrary payload bytes.
   `tests/source_generator.py` checks extracted symbolic Python templates against
   that model; extraction and the Python runtime remain external.
3. **Implementation patch.** [`implementation.py`](scripts/p0/implementation.py)
   exports the pinned Python package into a temporary workspace and applies our
   PICK/ROLL patch there. [`selection_bounds.py`](tests/selection_bounds.py) compares
   baseline and patched behavior with the native consensus verifier. The patch is
   a proposed change; it is not applied to the upstream submodule.

The original `introspection-lean` project is also reproduced and audited separately.
P8 imports its unchanged HashChain definitions, but does not yet instantiate the
composed Script unforgeability theorem. Builds,
proofs, byte checks, and differential tests provide different kinds of evidence;
passing one does not establish the claims covered by another.

## Current improvements

- An opcode-level Lean refinement of the 113-commitment `AllBlCllllf / 422`
  selection prefix, cleanup, and first two signature checks to the upstream pool model.
- A concrete signed-magnitude Script-number codec with a proved round trip and
  four-byte operand bounds, an executable prefix byte parser/interpreter, and
  proofs from commitment-loading bytes through selection to the upstream pool model.
- Complete generated-script **structural** soundness: all eight four-check gates,
  exact CODESEPARATOR suffix contexts, the ordinary signature, and the final
  single-true-item stack, composed with the actual selection transcript.
- Position binding from the same execution: every gate opening hashes to its
  selected commitment, all three tag inputs are identified in the original
  witness, and the 44-item witness length is derived rather than assumed.
- A concrete DER and public-key envelope frontend: accepted signatures have
  bounded scalars, each gate's short signature belongs to upstream `pairsD`,
  and successful verification implies the required public-key length by proof.
- BIP143 serialization for every hash-type byte and an ECDSA algorithm proved
  equivalent to upstream `ECV` over the stated abstract group operations, composed
  with all 33 signature checks. The concrete scalar order's primality is proved.
- Concrete secp256k1 group and public-key decoding, including coordinate-field
  primality, exact generator/group order, compressed-key soundness/completeness,
  and the complete-script theorem instantiated with these operations.
- A proposed four-byte Script-number limit fix for Python PICK/ROLL, represented by
  [`patches/pick-roll-number-limit.patch`](patches/pick-roll-number-limit.patch).
- Reproducible builds, axiom audits, source-byte checks, and 22 numeric boundary cases
  checked against Bitcoin Core.

The P1 validation includes 2,358 Lean runtime cases and 34 Bitcoin Core numeric
cases, with zero mismatches. These are separate from the original 22-case
patch regression suite; the Core cases overlap. Five new proof modules passed
individual kernel replays. See [the P1 record](verification/p1.json).

P2 adds 253 runtime checks with zero mismatches: 64 full-script generator fixtures,
four accepted synthetic spends, 132 cases denying each verifier call at each
level, 44 witness/context mutations, and nine parser cases. The verifier checks
an allowlist of exact `(scriptCode, signature, public key)` triples; it does not
perform ECDSA. Six new modules passed individual kernel replays.
See [the P2 record](verification/p2.json) and
[`full_script_sound`](lean/PQSBImprove/Segwit/Soundness.lean).

P3 strengthens this to
[`full_script_bound`](lean/PQSBImprove/Segwit/Binding.lean), closing the
opening-to-position gap without an honest-layout, distinct-commitment, or hash
injectivity premise. Four new modules passed individual kernel replays; the
extension audit covers 511 theorem constants with only the standard axioms.
All 384 new trace/mutation checks passed, including accepted executions with
duplicate commitments, deliberate synthetic hash collisions, and nonminimal
four-byte number encodings. See [the P3 record](verification/p3.json).

P4 adds [`parsed_full_script_sound`](lean/PQSBImprove/Segwit/ParsedSoundness.lean)
for a parser-backed verifier and a typed twenty-byte hash result. It preserves
P3's positional binding and proves the actual short-signature byte length equals
`derLen r + derLen s + 7`, connecting every gate to upstream `pairsD`.
The earlier hash/key-length proof arguments are discharged for this new frontend;
the hash algorithm, curve decoding, transaction digest, and ECDSA backend remain
unverified parameters. This does not prove that arbitrary P3 or Core acceptance
implies acceptance by the new frontend.

All five P4 modules passed individual kernel replays; its extension audit
covers 572 theorem constants with only the standard axioms. All 5,384 new Lean
runtime checks and 2,808 Core checks passed, as did the P1/P2/P3 regression suites.
The Core checks cover DER syntax and separate real ECDSA fixtures. Full PQSB
script fixtures still use synthetic crypto. See [the P4 record](verification/p4.json)
and [the frontend's exact scope](lean/README.md#parsed-signatures-and-numeric-length-bounds).

P5 adds [`ecv_full_script_sound`](lean/PQSBImprove/Segwit/ECDSASoundness.lean).
The verifier now constructs a BIP143 preimage, interprets its hash as a scalar,
computes the ECDSA candidate point, and checks nonzero points/scalars and the
coordinate equation. Accepted execution yields upstream `ECV` for all 32 gate
checks and the ordinary signature, retaining the actual commitment bindings,
DER bounds, exact suffixes, and each signature's own hash-type byte.
A kernel-checked Lucas certificate proves the concrete scalar order prime;
the theorem does not require that fact as an external hypothesis.

P5's remaining parameters are explicit: group/module operations, generator,
coordinate map, public-key point decoder, hash functions, and the supplied
transaction/UTXO context. P6 below discharges the curve parameters. SHA/RIPEMD
implementations and correspondence to an actual Core-accepted spend remain open.
An abstract module alone does not establish cardinality or generator order.
See [the P5 record](verification/p5.json) and
[the exact ECV boundary](lean/README.md#transaction-messages-and-ecv).
All eight new modules passed individual kernel replays, and the extension audit
covers 684 theorem constants using only standard axioms. The 16,678 new Lean
requests and 2,100 new Core checks passed with zero mismatches, along with the
existing P1–P4 regression suites. Synthetic full-script models and real Core
signature fixtures are reported separately.

P6 adds
[`secp256k1_full_script_sound`](lean/PQSBImprove/Segwit/CurveSoundness.lean).
It preserves all of P5's conclusions while fixing the curve group, generator,
x-coordinate map, and public-key decoder. Both field primes, the generator's
order, and the entire point group's cardinality are proved in Lean; no supplied
curve-order or cofactor assumption is used. The strict compressed, uncompressed,
and hybrid decoder is proved sound and complete against its coordinate/encoding
specification. High-S equivalence now uses the proved concrete coordinate symmetry.
See [the P6 record](verification/p6.json) and
[the curve proof boundary](lean/README.md#concrete-secp256k1-interpretation).

At P6, the remaining backend parameters were hashes and the transaction context.
P7 below supplies concrete reference algorithms, derives the context from raw
bytes and a UTXO lookup, and instantiates the upstream curve-counting facts.

All eight P6 modules passed individual kernel replays; the full extension audit
covers 759 theorem constants using only standard axioms. The new suite passes
3,773 Lean requests, 3,305 direct native key-parser comparisons, 160 native ECDSA
comparisons, and 152 Core transaction fixtures, with zero mismatches. The existing
ECDSA, BIP143, and encoding suites also pass. Concrete individual signature tests
are distinct from the earlier synthetic complete-script fixtures.

P7 adds [`concrete_spend_counted`](lean/PQSBImprove/Transaction/CountingSoundness.lean).
The checker parses the original serialized transaction, resolves the selected
input's complete outpoint in the supplied UTXO snapshot, derives the amount and
witness, and checks native P2WSH using concrete SHA256, RIPEMD160, and secp256k1
reference operations. The parser has an exact serialization equivalence and
injectivity theorem, including canonical CompactSize and witness encoding.

For a lock built from 113 fixed-r, SIGHASH_ALL reference openings, acceptance
either exposes a concrete SHA256, HASH160, or RIPEMD160 collision, or authenticates
one complete execution transcript. That transcript retains all 33 ECV checks,
DER constraints, and distinct original opening/tag indices even if commitment
values repeat. Its actual nine-message tuple satisfies the predicate counted by
upstream's theorem, now instantiated with proved concrete reduced-x fibers and
the special-coordinate threshold. Fixed prior disclosure sets are treated
separately, with an explicit undisclosed-index event and a union over possible
eight-opening subsets. No global hash injectivity or target-soundness assumption
is used.

The fixed script has exactly 201 non-push opcodes. Every successful prefix from
the derived 44-item witness has at most 232 stack items, with every item at most
520 bytes; its script is below 10,000 bytes. These universal Lean bounds do not
constitute a proof that Core's C++ interpreter implements the reference semantics.
The [P7 record](verification/p7.json) separates proofs, kernel replays, and finite
native differential evidence. The [detailed scope](lean/README.md#raw-transaction-soundness-and-counting)
states why this is not yet a composed security proof.

P8 connects this chain to the source-shaped generator and the pinned upstream
HashChain model. The same actual eight openings and three tags form one payload;
its verification and malleability are proved equivalent to the upstream
operations. An authenticated payload releases an honest prior transcript with
8 opening indices and 3 disjoint tag indices. Reusing values either gives the
indexed counting conclusion or exposes a duplicate reference secret or a SHA256
collision; occurrence-level knowledge is not assumed.

The finite probability layer now accounts for 256-bit reduction bias and the
shared alternative-hash table. For a fixed transaction and component hashes,
all 2,304 actual BIP143 preimages are distinct, and a uniform response table
splits exactly into non-ALL answers and nine independent ALL answers. This is
an ideal fixed-query experiment, not an adaptive or concrete-SHA256d theorem.
See [the P8 proof boundary](lean/README.md#source-generation-and-upstream-composition)
and [verification record](verification/p8.json).

Source inspection also identifies two essential distribution differences:
production search enumerates sequence/locktime candidates deterministically,
while the upstream Script game samples uniform nonces; key generation samples
secrets from separated cells, rather than uniformly from all 256-bit scalars.
The level's cap of one limits released arrangements, not signing retries.
These distinctions remain explicit in the trust register.

P9 constructs the reference openings from the actual separated-cell scalar
formula and proves canonical DER roundtrip, low-S range, distinct opening bytes,
and separation of all 226 signed values. The new
[`generated_key_spend_sound`](lean/PQSBImprove/Transaction/GeneratedKeySoundness.lean)
instantiates the full raw-spend chain with those keys; duplicate-secret exceptions
are eliminated by proof. The concrete SHA256d query table is identified with the
same event used by the finite probability bound.

The source-shaped capped arrangement enumerator now proves that an accepted cap
bounds the upstream arrangement count. An accepted released pair passing cap one
therefore has multiplicity exactly one; this is no longer a supplied counting
premise in that model. The independent exhaustive certificate also reuses the
pinned upstream search, without copying it.

P9 further proves the upstream conditional `GuessBound` at `1/spread` for ideal
independent cell offsets under any permutation distribution, with exactly zero
duplicate-secret probability. Separate SHA256/RIPEMD160 output types provide a
faithful finite hash-chain interface, honest-chain collision bounds and a weighted
fresh-query lemma. The full nonderivable-event reduction and adaptive signer
composition are still being completed. See [the P9 scope](lean/README.md#generated-keys-and-heterogeneous-security)
and [verification record](verification/p9.json).

P10 closes the literal classical **base hash-chain** forgery reduction under
faithful independent SHA256/RIPEMD160 ideal tables, including secret-dependent
targets and unconditional ideal setup collisions. Exact outside-query simulation
extends this bound to every finite byte-input length limit. It also proves
adaptive mixed digest-query simulation on actual BIP143 byte images and a returned
candidate bound without assuming the candidate was previously queried. The raw
accepted-spend counting event is connected to the same block predicate.

These are separate reductions: the real signer distribution, shared SHA256d and
component-hash execution, adaptive prior disclosures, and native implementation
correspondence still prevent a complete PQSB soundness/unforgeability claim.
See [the P10 scope](lean/README.md#adaptive-byte-query-and-hash-chain-reductions)
and [verification record](verification/p10.json).

P11 connects the generated-key signer's source-shaped candidate lookup, DFS,
tag plan and transaction digest cache. The four bisect probes are proved complete
for generated keys; each position has at most one passing signed candidate.
The actual first tag plan is checked against the arrangement cap, and successful
attempts retain their selected indices, signs, witness numbers and remaining pool.
Every transaction attempt makes at most nine distinct digest requests. The
zero-public-key filter is modeled explicitly rather than omitted from signing.

The raw-spend theorem now also works with one consistent pair of SHA256 and
RIPEMD160 functions, with exact specialization to the concrete reference checker.
Its literal HashChain disclosure reduction preserves the accepted witness bytes.
A separate fixed-family SHA256d reduction expands digest queries into two calls
to the same byte oracle and preserves the complete client result. Its probability
bound charges collisions over the entire family; it is not yet an adaptive
shared-oracle proof for component hashes and arbitrary SHA queries.

Candidate uniqueness does not establish the distribution of the first accepted
transaction or a simulation loss of one. Those composition obligations, native
implementation correspondence and quantum security remain open. See
[the P11 scope](lean/README.md#source-signing-and-shared-hash-refinements)
and [verification record](verification/p11.json).

P12 proves the exact support of the source-shaped signing attempt, including
optimized tag enumeration, the `near_keys` prefilter and the first-plan cap check.
Joint counting retains all nine 256-bit digest words and the shared zero-key
filter; the proved correction factor is less than `1 + 2^-117`, rather than an
assumed loss of one. A fresh fixed nonce-table scan has an exact first-success
law, including its returned position, consumed prefix and exhaustion result.

The new lazy SHA256d simulation permits arbitrary adaptive raw SHA queries,
including prequeried inner addresses, and charges `q*(q-1)/(2*2^256)` for `q`
raw calls. Accepted-witness locality needs only nine canonical and sixteen actual
short-signature digest cells; completing them adds at most 50 raw SHA calls.
Actual completed receipts establish agreement with the simulator's flat table
and transfer the same accepted result to the counting event.
Canonical ALL input labels are now independent of the component-hash function.
These results still require composition with adaptive contexts, prior disclosures
and the literal signing simulator. They do not prove native implementation
refinement, a random-oracle property of concrete SHA256, or quantum security.
See [the P12 scope](lean/README.md#exact-signing-support-and-lazy-sha-simulation)
and [verification record](verification/p12.json).

P13 instantiates the literal upstream `Simulatable` interface for a guarded
source search at all four supported levels, with loss below `1 + 2^-117`.
The simulator obtains the actual eight root and three tag replies and samples
its complete challenge using only disclosed roots. It never reads the hidden
scalar vector. The larger payload space permits arbitrary forged tag choices;
honest first-plan behavior does not restrict that adversarial space.

The source arrangement counter is also proved exactly equal to the capped
upstream count. Its accepted assignment family is proved nonempty. Fixed fresh
nonce-table first-success simulation retains the full released word block.
Guard failure is charged unconditionally in the ideal generated-key experiment.
The production setup refinement, actual puzzle checker, `ForgerBound`, adaptive shared-hash game,
native implementation refinement and quantum scope remain explicit boundaries.
See [the P13 scope](lean/README.md#literal-signing-simulation-with-general-payloads)
and [verification record](verification/p13.json).

The [formalization overview](lean/README.md) states the exact proof boundary and
remaining assumptions. These results improve proof coverage and model consistency;
they do not constitute a complete PQSB security proof or a performance improvement.

P14 proves the concrete upstream `ForgerBound` as well as `Simulatable` for
arbitrary forged tags and accepted ECV branches. Their composition with the
faithful heterogeneous HashChain game now has an explicit classical bound:
`Γ*B(Qh) + B(Qh) + nonceCharge + (Qc+1)*α`, with `Γ < 1+2^-117`.
The actual four source schedules have `α < 2^-b + 2^-123` for
`b = 87, 79, 71, 63`. This intermediate experiment uses independent full
challenge tables and uniform signing nonces; it is not yet the shared-SHA
production experiment.

Shared-hash work now connects completed component receipts to actual queries
in the same execution and proves an adaptive self-embedding query bound,
including private random coins. Alternative-context preservation is reduced
to explicit component collisions, duplicate-selection or self-embedding events.
Exactly 32-byte component inputs retain their real two-inner-SHA routing;
their owner aliases still require a causal probability argument.

The production deterministic schedule now has a Step1 theorem retaining its
actual exposure probability, and exact rejection couplings leave unused suffix
cells unchanged. Source-shaped mutable transaction writes are proved through
success, positive limits and natural exhaustion. Residual first-success/cache
conditioning, the complete shared-oracle composition and native implementation
refinement remain open. See [the P14 scope](lean/README.md#concrete-forger-bound-and-shared-hash-query-events)
and [verification record](verification/p14.json).

P15 derives canonical representatives from the actual finite query history.
Both inputs of any remaining component collision are now actual raw SHA
queries; an arbitrary representative chosen from the full hash table would
not justify a query-count birthday bound. Outside a formally bounded prediction
event, all three ALL-component digests occur before the canonical message's
first raw query. The same accepted witness and prior release record reach the
counted event through that prefix.

For at most `Q` raw queries of at most `B` bytes, the combined prediction and
collision charge is `Q² * (B+1-32) / 2^256 + Q*(Q-1) / (2*2^256)`, with natural
subtraction. This includes private coins, repeated queries and 32-byte inputs.
The 25 witness plus three ALL-component digest probes add at most 56 raw queries.
Exact adaptive prequery/first-success conditioning and the subsequent
query-limited rejection coupling are also proved. These results do not yet
identify the complete shared-oracle production game with the independent
challenge game. See [the P15 scope](lean/README.md#causal-query-histories-and-observed-signing-laws)
and [verification record](verification/p15.json).

P16 proves an exact factorization of the lazy shared-SHA execution into
independent first-layer, unowned-inner and flat tables, retaining the complete
result, raw transcript and cache even on failed runs. Actual generated 60-byte
reference roots use only the first-layer table; their RIPEMD160 images determine
the public pool. The earliest query of any of the nine canonical coordinates
has an actual execution cut whose prefix is invariant under replacing that
whole block. All BIP143 component messages now have a prefix/outside selector,
including the physical 32-byte SINGLE case, with prediction and collision
exceptions tied to that same raw log.

An executable duplicate-input check removes the previously fixed selected-index
premise. It is an explicit extra check, not a claim that local Script acceptance
implies transaction-wide validity. P16 also proves source-shaped DER and point
serialization, final witness assembly, and a public request-only simulator for
a fixed nonce schedule. Its successful-return bound pays one fiber factor,
without multiplying that factor by the number of attempts. The literal base
forgery event and exhaustion branch are retained.

The shared-oracle full-game composition, predictable prequeries and native
implementation correspondence remain open. See [the P16 scope](lean/README.md#actual-prefix-selection-and-fixed-schedule-simulation)
and [verification record](verification/p16.json).

P17 connects the same completed accepted trace to actual prefix counting, with
explicit receipt and coupling requirements. It proves the joint generated-key
loading law and confines honest source search and replies to the actual key
queries. Public transaction challenge programs retain the original shared SHA
table and cost at most 24 raw queries per challenge; their two base reductions
have the concrete generated-key bound. Successful prequery exposure and cache
refresh preserve the full first-success release with a query-count error.
The joint real-signing/accepted-spend probability theorem and native refinement
remain open. See [the P17 scope](lean/README.md#actual-accepted-prefixes-and-shared-byte-base-reductions)
and [verification record](verification/p17.json).

P18 constructs the completed counting execution from an actual good cache and
preserves private-client result/log/cache with a `Q + 58` completion budget.
It combines prequeries, successful or exhausted signing, and postqueries with
error `(2 * Qpre + Qpost) * upperRate`, retaining both full observations.
Actual offered disclosures give the curve count, and programming the released
block preserves the bound for distinct forged contexts or exposes a recorded
collision. The fresh-round base-forgery branch now has the original shared-byte
bound. Charged verifier metadata, physical component-dependent signing addresses,
their final joint composition and native refinement remain open. See
[the P18 scope](lean/README.md#complete-signing-observations-and-concrete-completion-data)
and [verification record](verification/p18.json).

P19 compiles the actual reference verifier into charged shared SHA/RIPEMD
queries, including raw parsing, UTXO-associated context, both P2WSH hashes and
the actual witness script. It proves full execution equality and computes the
accepted trace/address metadata from original witness bytes. Actual CLI
component prereads yield nonce labels independent of future challenge answers;
the physical scan return and an enriched prephase comparison are also proved.
The hidden cache left by rejected signing attempts and its post-signing
continuation still need a joint coupling. The final protocol bound and native
refinement remain open. See [the P19 scope](lean/README.md#charged-verification-and-physical-signing-addresses)
and [verification record](verification/p19.json).

P20 derives accepted-prefix counting data from the actual generated-key/raw
execution: original acceptance, Prepared/UTXO binding, queried collision
witnesses, trace metadata and one completion share the same final cache.
Private-coin raw-table reductions retain full observations and explicit
birthday/causal charges. Ordered signing-query labels reconstruct the hidden
post-signing routing state without replaying failed attempts. A lossless table
law combines the fresh post completion with the original pre-observation.
The remaining counting composition must handle the adaptively chosen released
block, particularly targets queried before signing; the fixed-block theorem
alone does not justify that step. See [the P20 scope](lean/README.md#whole-execution-completion-and-post-signing-routing)
and [verification record](verification/p20.json).

P21 proves that a fresh signing table restricted along the actual adaptive
injective schedule can be replaced by independent position-indexed words
sampled before the original table. Successful whole observations then transfer
to the public request simulator with one simulation factor. Previously queried
targets admit a two-alternative counting bound even when the released address
is adaptive. Original private trees retain generated-root replies, and a thin
post router exposes canonical targets at the unchanged query budget. The
remaining physical assembly includes the dynamically generated verifier pool
and virtual scan-prefix provenance; complete protocol soundness is still open.
See [the P21 scope](lean/README.md#adaptive-signing-draws-and-old-target-counting)
and [verification record](verification/p21.json).

P22 chooses the verifier pool from the actual 113 queried root replies inside
the original experiment and derives the complete physical pre/sign/post
comparison, including signing exhaustion. Joint old/fresh target counting now
has charge `(3*Qpre+Qpost)*alpha` for its precise virtual-history event. That
event still needs the accepted-spend bridge: rejected signing words are hidden,
and removing their receipts does not automatically preserve causal safety.
A restored post cache and owner-sensitive first-access cut support this bridge.
A public decoder extracts the base payload directly from witness bytes with 19
charged hash queries; its derivability agrees with any payload matching that
witness. Complete protocol soundness remains open. See
[the P22 scope](lean/README.md#generated-execution-and-public-witness-decoding)
and [verification record](verification/p22.json).

P23 charges generated-pool guard failure in the unconditioned alpha/RIPEMD
experiment and makes freshness of the successful release explicit. The
concrete comparison now supports a fresh offered event with exposure
`(3*(Qpre+4)+Qpost)*upperRate`, retaining signing exhaustion. Fresh programming
preserves the entire physical prephase, while retained scan receipts and
actual component pairs agree with the restored post source. A public
request/witness adapter has the original full-byte base bound
`securityBound(Q+19)`. The accepted-spend bridge still needs causal erasure
accounting and treatment of forged openings that overlap programmed SHA
addresses; neither is assumed away. See
[the P23 scope](lean/README.md#fresh-releases-and-retained-physical-history)
and [verification record](verification/p23.json).

P24 implements the public offered continuation and its original base-game
adapter with budget `Qpre+Qpost+34`. It handles forged 32-byte openings at
programmed SHA addresses by an explicit alternate decoded payload; the
remaining equal-tag branch yields an actual same-run SHA collision. Restored
post acceptance now supplies the actual generated pool, trace, metadata and
component receipts. Exact causal-erasure exceptions and a coordinate-level
finite-window bound are proved separately. Their routing instantiation and
the reverse public-program law still need composition, so complete protocol
soundness remains open. See
[the P24 scope](lean/README.md#public-offered-programs-and-causal-erasure)
and [verification record](verification/p24.json).

P25 derives the concrete rejected-coordinate window charge, preserves the
successful candidate's public receipts, and proves counting against the
retained scan history. It connects the public patch preparation to the real
cache, absorbs the actual 113-root loader without exposing its private query
log, and extracts the base adversary's witness directly from spending bytes
without extra queries. A discarded physical prefix preserves the original
base budget. The literal honest-request interpreter is also proved. Final
accepted-spend transfer and the original-game composition remain open. See
[the P25 scope](lean/README.md#retained-scan-windows-and-public-game-interfaces)
and [verification record](verification/p25.json).

P26 combines setup and raw-query exceptions for the actual generated
spending-byte verifier in one unconditional experiment. It constructs a
genuine retained selector and its accepted-witness curve event, derives the
concrete erased-history probability event from restored execution, and
preserves generated keygen and public randomized adversary sampling in the
reverse comparison. Setup absorption is now an equality of oracle programs,
valid for stateful handlers. Final event alignment, cached winning
classification and the complete same-game bound remain open. See
[the P26 scope](lean/README.md#actual-acceptance-and-generated-game-comparisons)
and [verification record](verification/p26.json).

P27 connects the actual root-reply-driven signer and completed verifier to
source execution, proves the retained exception is a visible event, and
derives opening/tag authentication from literal honest derivability.
The base winning classifier's extra reads are proved cached. All 22 new
modules have individual kernel replays. Final probability assembly and
native implementation correspondence remain open; legitimate released
signature reuse is an explicit branch, not a negligible failure event. See
[the P27 scope](lean/README.md#physical-program-visible-events-and-derived-authentication)
and [verification record](verification/p27.json).

P28 proves the exact joint completed-source comparison and its averaging,
instantiates the cached public/dummy base bound, and derives the actual
recovered patch/source identity. Visible collision safety now excludes the
released-word/equal-tag branch using logged inputs of different lengths.
The released field label can be bound to the exact BIP143 context using
actual component receipts. All fourteen new modules have individual kernel
replays. The final unconditional original-game assembly remains open; the
accepted-Boolean projection alone does not retain causal safety. See
[the P28 scope](lean/README.md#joint-source-comparison-and-visible-acceptance-branches)
and [verification record](verification/p28.json).

P29 carries the actual accepted transaction and its freshness condition through
the original generated execution and into the same visible offered/idle games.
Full causal safety is consumed before source comparison; only visible collision
safety and a prediction-or-window alternative enter the event. The actual
supported offer now has a joint curve/window bound. Accepted Script execution
also supplies the eight opening-hash receipts needed by the public decoder,
whose complete cache footprint is proved. All nineteen new modules have
individual kernel replays. The remaining event-to-base and final bound assembly,
and native implementation refinement, are still open. See
[the P29 scope](lean/README.md#fresh-spend-reduction-and-witness-read-provenance)
and [verification record](verification/p29.json).

P30 derives recovered root values and disclosure records from the actual
generated execution, removing those semantic premises from the accepted-spend
classification. Actual verifier receipts now prove that the public decoder
preserves the full cache. Instrumented offered and idle base games have numeric
bounds with public budgets `Qpre+Qpost+34` and `Qpre+Qpost+23`, respectively;
their discarded scan/verifier work is erased only in the static winning event.
The exact ideal setup law retains the full generated root vector shared with
later work. All twenty-two new modules have individual kernel replays. The
source-event-to-base connection and final unconditional probability assembly
remain open, along with native refinement. See
[the P30 scope](lean/README.md#generated-root-provenance-and-instrumented-base-bounds)
and [verification record](verification/p30.json).

P31 derives the actual offered acceptance split into a curve/window exception
or the public decoder's base winning event. The idle branch uses only actual
verifier-suffix collision safety and preserves the decoder cache. Exact sampling
laws now carry both numeric base bounds into the original joint background,
retaining the original public client and offer. Complete public-program event
assembly remains open. See [the P31 scope](lean/README.md#actual-accepted-branches-and-original-sampling)
and [verification record](verification/p31.json).

P32 closes the numerical soundness bound for the **original classical ideal-table
experiment**. `GeneratedSoundness.original_bound` bounds actual accepted-and-fresh
spending bytes, retaining generated setup, the finite production nonce prefix,
all public queries and the single signing session. It has no residual event
probability or caller-supplied soundness premise. Independent public-client
randomization preserves the same bound. Ordinary successful RFC6979/ECDSA signing
and the source Jacobian normalization/doubling/addition formulas receive separate reference
proofs. External Python/Core correspondence and quantum-query security remain open.
See [the exact theorem and scope](lean/README.md#original-accepted-spend-numerical-soundness)
and [verification record](verification/p32.json).

P33 derives the optimized source multiplication tables and loops from their
construction, through exact integer modular assignments. All 960 generator-table
points are proved valid and nonzero before the single batch inverse; the resulting
64 rows and both scalar-window paths have proved group meaning. Successful
ordinary signing now reaches exact DER/compressed bytes, and the eight source
candidate tests imply all 33 checks in forward tail execution. Full commitment
selection and foreign runtime correspondence remain separate.

The final classical bound also has a kernel-checked nonvacuity example: level 55,
`B=4,000,000`, `T=2^32` and `Qpre=Qpost=2^20` give probability below `2^-10`.
This conservative example is not a practical security-bit claim. A separate exact
script-cost proof gives 272 SHA calls, or 340 including the current report and
completion, on the expected-script branch. The global bound still retains 80068;
differing scripts keep their actual SHA-collision branch. See
[the P33 scope](lean/README.md#source-integer-arithmetic-and-quantitative-certificates)
and [verification record](verification/p33.json).

P34 closes conditional honest raw-spend acceptance. The actual first-plan/cap
builder, eight source candidate/item results and successful finite integer/RFC
signing imply complete commitment selection, all 33 checks, native witness limits,
and acceptance of the serialized one-input/one-output transaction by both
`verifyConcrete` and `verifyGenerated`. Parsing, P2WSH binding and the signing
context are derived from those bytes and the actual UTXO lookup. No verifier or
parser success is assumed. Extracting all those observations directly from a
returned complete nonce search is the next composition step.

The source DER parser, compressed point decoder and integer ECDSA verifier also
have exact Boolean correspondence to the reference byte backend for 33-byte keys.
The source DER parser's wider syntax is reconciled through the actual scalar
range guard. Query receipts now prove that all completion reads are already
cached when opening hash types have derived ALL provenance; every literal call
and cache field is preserved. Global query budgets remain unchanged. See
[the P34 scope](lean/README.md#honest-raw-spends-and-source-byte-verification)
and [verification record](verification/p34.json).

P35 removes the intermediate successful-check and witness premises from the
search-to-spend result. The actual successful mutable search and finite ordinary
integer/RFC signing call now derive all frames, the first tag plan, complete
witness construction and raw transaction acceptance at the returned nonce fields.
The literal source transaction serializer also reaches the same accepted bytes,
with its automatic witness flag, input-attached witness and checked integer widths.
The source `model.py.check` wrapper now has a failure-aware correspondence that
retains malformed-DER errors, non-ALL errors and low-S normalization.

A public memoizing oracle compiler preserves the original result and full logical
query history under any table sampler. A proved uniform footprint bound yields a
real external query budget. The sixteen short-mode completion slots and actual
components are cached without assuming ALL opening types. The fixed verifier's
smaller footprint and integration into the final security reduction remain to be
proved; global 80068 and conditional 340 budgets are unchanged. See
[the P35 scope](lean/README.md#actual-search-results-source-serialization-and-query-memoization)
and [verification record](verification/p35.json).

P36 proves accepted raw bytes from a single successful signing-and-serialization
entry point. `SourceSigningSpend.bytes_sound` covers the finite mutable search;
`SolverSigningSpend.bytes_sound` covers arbitrary parsed solver reports that the
host independently rechecks. Both use the program's own public key, final nonce
fields, exact witness and actual UTXO amount. Intermediate search/sign/frame/packing
successes are derived. Solver report correctness, claimed counts and coverage are
not assumptions of these output-correctness results.

The memoizing public verifier now has proved external SHA budgets of 82 for the
fixed script, 100 with checked metadata/completion, and 102 with raw transaction
preparation/P2WSH envelope on the expected-script byte branch. Original results
and full chronological logical histories are retained. Different accepted scripts
keep the actual hash-collision alternative. At P36, the final probability theorem still
used 80068: lazy-cache/collision/causal-event transport and the global reduction
must be proved before substituting 102. Accepted solver-output correctness also
does not identify solver report order/distribution with the fixed-prefix security
experiment. See [the P36 scope](lean/README.md#complete-source-signing-entry-points-and-public-query-bounds)
and [verification record](verification/p36.json).

P37 adds a public reduction with a uniform 102-query budget. Its byte-only branch
retains the original result and complete logical history for the expected script;
a different script triggers only a two-input SHA probe. Original acceptance implies
either preserved acceptance or an actual collision in the reduction's own external
query log. The exceptional outcome is explicitly labeled as a collision.

Memoization now preserves the concrete lazy handler's failure flag on all paths
and its whole result/cache on good paths. First-access history proofs preserve
collision and causal-prediction events, including receipts from actual good lazy
execution. At P37, the full original probability theorem still used 80068: the remaining
integration must handle unchanged query prefixes, offered/idle signing branches
and final event transport. Separately, the copied-prefix streaming SHA loop now
reaches the exact accepted raw-byte endpoint, and actual final TagLock setup checks
reduce to the existing unconditioned duplicate-commitment abort charge. See
[the P37 scope](lean/README.md#public-branch-reduction-lazy-cache-refinement-and-source-setup)
and [verification record](verification/p37.json).

## Upstream gaps and what P0 closes

This comparison is against the pinned commit, not every version of upstream.
Upstream already proves counting and algebraic results, pool-model properties,
abstract one-time security, and capped retry bounds. In particular,
`Introspection.Script.Construction.unforgeable` exists: the remaining security
gap is its concrete instantiation and composition. See the upstream
[PQSB coverage and gaps](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/pqsb-lean/README.md#not-formalized-in-this-library)
and [Introspection scope](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/Paper/introspection-lean/README.md#malleable-multi-time-signatures-commit-and-reveal-signatures-and-the-script-theorem).

| Gap at the pinned baseline | Our contribution | Current boundary |
| --- | --- | --- |
| The pool model rejects out-of-pool depths, while real ROLL can reach other stack items; its byte-length exclusion was left informal. | Prove above-pool exclusion from number/digest lengths and below-pool exclusion using cleanup plus the signature guard. | P4 derives length interfaces; P7 supplies concrete reference hashes/curve and raw transaction association. Universal native implementation correspondence remains open. |
| Symbolic depths and layout arithmetic did not give a primitive-execution refinement to the pool model. | P0/P1 connect selection, cleanup, and the first two checks to `tagPoolRunDepth`; P2 composes complete execution; P3 binds each gate opening and tag input to that same selection. | Proved for the fixed 113-commitment `AllBlCllllf / 422` construction inside Lean's stated interfaces. |
| The Python PICK/ROLL model omitted the four-byte operand check used in our semantics. | A separate patch fixes the check; 22 cases have six baseline model/Core mismatches and zero after patching. | Regression evidence for these cases, not equivalence of the entire Python and Core interpreters. |
| A proof of our modeled schedule needs a connection to generated script bytes. | P8 proves arbitrary-payload equivalence of an independent source-shaped generator and the verified script, with extracted symbolic Python checks. | Source extraction/runtime correspondence and Core-to-model simulation remain open; the universal Lean result is distinct from external evidence. |
| The complete ECDSA blocks and concrete security composition remain disconnected. | P2–P6 connect selection, DER, BIP143, all 33 ECV facts, and concrete secp256k1. P7 adds raw transaction/UTXO/witness binding, concrete hashes, indexed provenance, curve fibers, and membership in the counted predicate. | P8 connects actual values to literal upstream HashChain verification/derivability and honest release, with explicit duplicate/collision exceptions. P14 instantiates `ForgerBound` and `Simulatable` and composes the independent-challenge bound. P15 derives observed signing laws and causal query witnesses. P32 closes the original finite classical ideal-table composition. Native Core/Python correspondence and quantum-query security remain open. |
| Concrete curve facts, implementation nonce distributions, uncapped retries, quantum queries, and other schedules need further treatment. | P5/P6 prove both primes, generator and group orders, and exact key decoding. P7 instantiates `CurveData`, the two/four reduced-x fiber bounds, threshold facts, and counting theorems. | Concrete curve/counting premises are closed inside Lean. Native implementation refinement and the remaining distributional/security obligations are open. |

## Remaining trust boundaries

The current results have two distinct scopes. The deterministic raw-byte reference
checker derives transaction/UTXO association, P2WSH binding, all 33 ECV checks,
DER constraints, selected commitment occurrences and the upstream counting
conclusion using concrete Lean hashes and secp256k1. P32 additionally proves a
complete numerical accepted-and-fresh probability bound for the original
**classical ideal-table** generated experiment. These statements do not identify
concrete SHA256/RIPEMD160 with random tables.

- **Implementation correspondence:** source-shaped generator/search/serialization
  and cryptographic formulas have Lean proofs. Universal refinement of the pinned
  Python runtime, hashlib/HMAC, compiler and Bitcoin
  Core acceptance to these semantics remains open. Finite differential tests are
  evidence, not equivalence proofs. P33 proves optimized multiplication through
  literal integer assignments, without identifying Python VM execution.
  P36 derives honest raw-spend acceptance from one successful finite source
  signing-and-serialization result, for mutable search or host-rechecked solver
  reports. Native execution and unbounded-loop termination remain separate.
- **Security scope:** the numerical theorem uses one signing session, one finite
  production-schedule prefix, ideal independent separated-cell offsets, and ideal
  independent SHA/RIPEMD tables. The event requires an accepted transaction with
  distinct input outpoints and a prepared BIP143 context different from the
  released context, when one exists. It is not a theorem for every accepted spend,
  real RNG/setup-abort conditioning, arbitrary retry protocols, efficient simulation
  or quantum oracle queries. Solver launches retain at most 256 hits in arrival
  order before sorting. P38 proves the modeled report stream preserves first
  success under explicit coverage/no-overflow conditions; native execution,
  adaptive overflow accounting and batch lookahead remain separate obligations.
- **Ledger:** the UTXO snapshot is an explicit input. Its authenticity, uniqueness,
  unspentness and chain provenance, as well as remaining transaction/block-wide
  validity checks, are not established by this local spending checker. The
  probability theorem fixes that snapshot before setup/table sampling. An actual
  target funding script depends on the generated pool and its hash query; the new
  public funding constructor models that dependency, but its security-game
  integration still requires a dynamic coin interface. Conditioning the existing
  fixed-snapshot theorem does not establish that extension.
- **Verification tools:** Lean's kernel, `propext`, `Classical.choice`, `Quot.sound`,
  imported environments and the checking toolchain remain trusted. Individual
  `leanchecker` replays use imported environments; they are neither a second kernel
  implementation nor fresh replays of every dependency. Axiom audits do not prove
  theorem hypotheses.

The [trust register](lean/README.md#trust-register) gives the detailed interfaces.
**Full external protocol verification remains open.** P32 closes the original
classical model's probability composition; it does not close native implementation,
ledger or quantum-security boundaries. No target soundness premise, new logical
axiom, `sorry`, `native_decide` or disabled kernel check was introduced.

## Reproduce

Install Git, Python 3.12 or later, elan with the pinned Lean toolchain, and Rust/Cargo
with a C/C++ toolchain for Bitcoin Core's consensus library.

```sh
git clone --recurse-submodules --branch research https://github.com/syncyberg/PQSB.git
cd PQSB
# For an existing checkout:
git submodule update --init --recursive

python3 scripts/p0/reproduce.py pqsb --cache
python3 scripts/p0/reproduce.py introspection --cache
python3 scripts/p0/reproduce.py selection --cache
python3 scripts/p0/audit.py pqsb
python3 scripts/p0/audit.py introspection
python3 scripts/p0/audit.py selection
python3 scripts/p0/check_source.py

cargo build --release --locked --manifest-path upstream/PQSB/pqai-btc-everything/implementation-app/verifier/Cargo.toml
python3 tests/selection_bounds.py --baseline
python3 tests/selection_bounds.py
python3 tests/bytecode.py
python3 tests/segwit.py
python3 tests/source_generator.py
python3 tests/key_material.py
python3 tests/arrangement_search.py
python3 tests/binding.py
python3 tests/encoding.py
python3 tests/sighash.py
python3 tests/ecdsa.py
python3 tests/curve.py
python3 tests/hashes.py
python3 tests/transactions.py
python3 scripts/p0/check_public_tree.py
```

The baseline test expects the six known upstream model/Core mismatches; the patched
test requires zero. The patch is applied to an automatically removed temporary
workspace under ignored `artifacts/p0/`. The submodule itself stays unmodified.
The scripts reject an uninitialized, dirty, or incorrectly pinned upstream checkout.
Raw build logs and private `jcbase` notes remain local and ignored. Documentation is
maintained in English.

The dependency is pinned by a Git commit, not a tracking branch. For an upstream
upgrade, review the upstream changes, adapt or retire patches, and check the Lean
interfaces and generated bytes again. Update the gitlink, expected revision in
`scripts/p0/layout.py`, dependency manifests where needed, and verification metadata
together. Rerun both upstream builds/audits, our extension build/audit and kernel
replays, source checks, and baseline/patched regression tests; never carry old
verification results forward as evidence for a new pin. Keep the submodule clean.
The initial public snapshot remains in Git history; this layout replaces its
vendored upstream files with the explicit dependency.
