# PQSBImprove: fixed-script refinement to ECV

This package contains our selection proofs and concrete byte-execution extensions.
It imports the original `PQSB` and `Introspection` libraries from the two Lean
projects in the pinned `../upstream/PQSB` Git submodule. It does not redefine or
copy those libraries. Upstream results retain their original namespaces; our
extensions use the `PQSBImprove` namespace.

## Integration with the upstream projects

[`ModelBridge.lean`](PQSBImprove/Selection/ModelBridge.lean) imports upstream
`PQSB.MultiPins113`. Its `regroup_poolRun` theorem equates our eleven-selection
schedule with upstream `PQSB.tagPoolRunDepth`; the checked-prefix theorem then
uses this bridge. With `pool.Nodup`, upstream `PQSB.tagPoolRun_of_depth` also gives
the entry-driven `PQSB.tagPoolRun` result. We preserve those upstream definitions.
The encoding extension also imports `PQSB.DER`: our byte parser is connected to
upstream's original `derLen` and `pairsD`, without copying or changing them.

The independent upstream `introspection-lean` package supplies abstract security
theorems. P8 imports its literal HashChain verifier, request transcript and
derivability relation. No theorem here yet instantiates
`Introspection.Script.Construction.unforgeable`. The current bridge binds the
complete Script's openings to a pool-model result and derives `ECV` facts using
our message construction and explicit ECDSA operations. P6 supplies concrete
secp256k1 points and key decoding. P7 derives the context from serialized bytes
and a UTXO lookup, supplies concrete hash reference algorithms, authenticates
original occurrence indices, and instantiates upstream curve-counting predicates.
P32 closes the original one-session classical ideal-table probability composition; P38 improves its raw exception budget. Native implementation correspondence and broader security-game claims remain open.

Our Lean package is not distributed as a patch to upstream. The separate
[Python patch](../patches/pick-roll-number-limit.patch) changes the interpreter's
PICK/ROLL operand-length check in a temporary test workspace. It neither changes
the upstream script generator nor establishes the Lean theorem: that theorem is
kernel-checked against our declared opcode semantics. Differential testing checks
whether the patched interpreter agrees with Core on the selected boundary cases.

## Build and check

From the repository root:

```sh
git submodule update --init --recursive
python3 scripts/p0/reproduce.py selection --cache
python3 scripts/p0/audit.py selection
python3 scripts/p0/check_source.py
```

Or run `lake build` from this directory after fetching the pinned dependencies.
The manifests retain Lean 4.36.0 and upstream's exact Mathlib dependency revisions.
The package uses a [Lake local path dependency](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/),
so both upstream projects are loaded directly from the submodule. P8 adds the
Introspection path dependency and its exact pinned VCVio, QuantumFoundations,
PolyFun and CSLib revisions; common dependency revisions are unchanged. The
HashChain adapter uses legacy imports because the pinned Introspection sources
are legacy Lean modules; earlier proof modules remain unchanged.

## Proven refinement

`PQSBImprove.Selection.checked_prefix_refines` proves that successful opcode
execution of the 113-commitment `AllBlCllllf / 422` selection prefix, its 102-item
cleanup, and the first two signature checks refines upstream's
`PQSB.tagPoolRunDepth` with the same selected commitments.
Arbitrary witnesses and unrestricted ROLL arguments are allowed. Four-byte number
operands cannot pass a 20-byte digest check; a selection below the pool leaves a
20-byte original after cleanup, which cannot pass the subsequent public-key length
check. Duplicate-free commitments also give the upstream entry-driven pool model.

| Module in `PQSBImprove/Selection/` | Responsibility |
| --- | --- |
| `PoolIsolation.lean` | Byte-length separation and pool isolation |
| `TraceBridge.lean` | Raw selection traces to the pool model |
| `ScriptSemantics.lean` | Numeric and byte-stack execution interfaces |
| `ProgramBridge.lean` | The concrete eleven-selection schedule |
| `Opcodes.lean` | Primitive opcode execution and schedule refinement |
| `ModelBridge.lean` | Connection to upstream `PQSB.MultiPins113` |
| `VerifiedSelection.lean` | Complete checked-prefix refinement |
| `SourceCertificate.lean` | Encoded instruction certificate |

`SourceCertificate.lean` checks the instruction encoding against a byte fixture.
`check_source.py` compares the fixture to the unchanged upstream Python generator
at levels 64, 72, 80, and 88, using one dummy commitment/key fixture per level.
The compared region is the selection, cleanup, and first signature gate, not the
entire transaction. Other schedules and arbitrary generator inputs are outside
this external check.

## Concrete byte refinement

The soundness-first continuation supplies five independent modules:

| Module in `PQSBImprove/` | Responsibility |
| --- | --- |
| `ScriptNum.lean` | Signed-magnitude little-endian encoding/decoding, round trip for every integer, and four-byte operand bounds |
| `Bytecode.lean` | Executable direct-push/opcode decoding and stack execution for the prefix subset |
| `BytecodeSoundness.lean` | Successful executable operations and programs imply the existing `Step`/`Eval` relations |
| `PrefixCertificate.lean` | Generic encode/decode proof for template literals below 256, and parsing of all four certified prefixes |
| `CommitmentLoading.lean` | Arbitrary typed commitment bytes load in the proved order and connect to the real selection trace |

`PQSBImprove.Bytecode.loaded_prefix_refines` is the P1 theorem. Given
`pool : Fin 113 → Fin 20 → UInt8`, an arbitrary witness, a supported limit, and
successful execution of `lockPrefixBytes pool limit`, it returns an actual
selection execution and the same eleven selected commitments in upstream
`tagPoolRunDepth`. The witness is not assumed well formed or honestly generated.
The theorem does not merely assert the existence of an unrelated pool-model run.
It has no caller-supplied number codec and no assumption about a preloaded stack.

The remaining cryptographic interfaces are explicit: `Crypto.hash` must always
return twenty bytes, and `Crypto.verify = true` must imply a 33- or 65-byte key.
Neither interface asserts that ECDSA or a concrete hash implementation is verified.
The P1 parser rejects instructions needed after this prefix. P2 below extends it
to the full generated script. Neither interpreter implements all Bitcoin opcodes
or consensus resource/flag checks.

The proof is compositional: individual encoded operations decode correctly, then
lists of operations, commitment pushes, and the fixed prefix are composed. All
proof terms are checked by Lean's kernel; no `native_decide`, new axiom, or `sorry`
is used. This reduces open semantic interfaces, not the size of Lean's kernel TCB.

`python3 tests/bytecode.py` checks the concrete implementation against upstream
numeric encoding and Bitcoin Core numeric cases. It also executes valid and
mutated loaded prefixes using explicitly synthetic crypto. These tests are not
proofs or cryptographic tests. One positive case intentionally omits the ordinary
signature: the prefix still succeeds because the final CHECKSIG has not run.

## Complete-script structural soundness

[`PQSBImprove.Segwit.full_script_sound`](PQSBImprove/Segwit/Soundness.lean)
starts from acceptance of the **entire** `fullBytes pool first pub` script, with
an arbitrary witness. The commitment pool has type `Fin 113 → Fin 20 → UInt8`,
the first limit is one of 55, 56, 57, 58, the other seven limits are 59, and the
final public key fits a direct push of at most 75 bytes. Successful verification
still requires the stated 33/65-byte key-length interface. No honest-witness
layout, intermediate stack, successful prefix, or abstract soundness theorem is
assumed.

| Module in `PQSBImprove/Segwit/` | Responsibility |
| --- | --- |
| `Interpreter.lean` | Executable byte decoder, CODESEPARATOR state, CHECKSIG, and exact final-stack acceptance |
| `Encoding.lean` | Generic parser certificate for encoded instructions, including exact separator suffixes |
| `Gates.lean` | Four checks per gate, short-signature length, four-item consumption, and repetition |
| `SpendTail.lean` | All gates followed by the ordinary signature and a single true stack item |
| `Construction.lean` | Full fixed construction and decomposition of its execution |
| `Soundness.lean` | Composition with the actual selection trace and upstream pool-model result |

The result extracts eight frames `(B, opening, A, short)` from the same execution.
Before gate `i` it proves `verify(before, opening, A)` and
`verify(before, short, B)`; after that gate's separator it proves
`verify(after, opening, B)` and `verify(after, short, A)`. Each short signature has
the prescribed byte length. Each gate consumes exactly its four items, leaving
the ordinary signature for the final CHECKSIG. Successful acceptance requires
exactly `[[1]]`, so an absent ordinary signature or extra residual item cannot be
accepted. The ordinary signature is verified with the suffix after the last
separator, including the last two CHECKSIGVERIFY instructions and the public-key
push/CHECKSIG.

The initial context is the full encoded script. Every later context is the exact
byte suffix after the last executed separator, including later separators.
Pushed bytes such as `0xab` and `0xac` are data, not context changes or checks.
`decode_full` proves this for all typed commitment values and permitted key bytes,
not just the source fixtures. The signature hook receives these suffixes; it does
not yet compute BIP143 digests or parse a signature's sighash byte.

The theorem also returns the actual `Eval`/`Execution` selection trace, the guard
at the same pre-gate stack, and the corresponding `tagPoolRunDepth` result.
P2 itself does not prove `es i = hash true (frames[i].opening)`. The P3 extension
below supplies that fixed-index preservation argument from the same execution,
without adding the equality as an input premise.

`python3 tests/segwit.py` compares 64 entire script fixtures with the pinned Python
generator and exercises all four parameter levels. It denies each of the 33
verifier calls in turn, mutates contexts and witness items, and checks separator
bytes inside pushes. All 253 checks pass. The hash and context-sensitive verifier
are synthetic; these tests establish non-vacuity and regression evidence, not
ECDSA correctness, Core equivalence, or a security reduction.

P2 removes the unproved full-script parsing, suffix tracking, gate repetition,
and final-stack steps **inside our model**. It adds no cryptographic hypothesis
beyond P1's hash/key-length interfaces, and no logical axiom. This reduces the
semantic proof gap; it does not shrink Lean's kernel or verify external tooling.

## Opening and tag position binding

[`PQSBImprove.Segwit.full_script_bound`](PQSBImprove/Segwit/Binding.lean)
is the P3 theorem. It retains all P2 conclusions and proves:

- For each `i : Fin 8`, the opening in gate frame `i` is exactly the byte string
  at original witness index `5*i + 2`, and `hash true frame.opening = es i` for
  the same `es` returned by the actual selection trace and upstream pool model.
- For each `g : Fin 3`, the byte string at original witness index `42-g` hashes
  under `hash false` to that trace's selected tag commitment `ts g`.
- The witness contains exactly 44 elements. This is a consequence of accepted
  execution, not an assumed input shape.

Indices are zero-based and top-first; the witness script itself is excluded from
this byte stack. `hash true` models HASH160 and `hash false` models RIPEMD160,
still through the explicit length interface. These are byte-level identities,
not claims about recovering preimages of concrete cryptographic hashes.

| New module | Responsibility |
| --- | --- |
| `Selection/WitnessTrace.lean` | Exact erasures/authentication on the witness suffix; forward index preservation and reverse index recovery |
| `Selection/WitnessProjection.lean` | Project real block execution into that trace after deriving pool isolation |
| `Selection/OpeningBinding.lean` | Certify the fixed schedule, surviving opening indices, original tag indices, and cleanup correspondence |
| `Segwit/Binding.lean` | Bind the extracted gate frames and tag inputs to the same selected commitments in the complete-script theorem |

The proof first uses the accepted continuation to derive that all eleven
selections hit the original pool. A generic projection then tracks every fixed
numeric fetch and tag erasure on the remaining witness, with the exact current
pool size. A checked schedule certificate identifies each authentication read.
Later erasures preserve all earlier opening positions; reversing the erasures
also identifies the original witness indices. The 102-item cleanup leaves that
same suffix for the eight gates. The proof tracks occurrences, so it does not
require distinct commitments or hash injectivity. Nonminimal numbers are not
excluded by an extra premise.

This closes T9 inside the Lean model while leaving the existing hash/key-length
interfaces unchanged. It does not define DER signatures, curve points,
transaction digests, or a concrete `ECV` relation.

`python3 tests/binding.py` adds 384 checks: 128 accepted operand traces across
all four levels, 128 corrupted-opening rejections, and 128 corrupted-tag
rejections. Among the accepted traces, 64 use duplicate commitments and deliberate
synthetic hash collisions, and 64 use nonminimal four-byte numbers; those groups
overlap. The observer records the actual hash and signature operands and delegates
all state transitions to the executable interpreter. The opening-rejection tests
allow the modified opening through the synthetic signature verifier, so rejection
must come from its commitment check. All checks pass. These remain finite,
synthetic-crypto regression tests, not cryptographic validation or Core equivalence.

## Parsed signatures and numeric length bounds

[`PQSBImprove.Segwit.parsed_full_script_sound`](PQSBImprove/Segwit/ParsedSoundness.lean)
is the P4 theorem. Its acceptance premise uses a new executable frontend around
an abstract cryptographic backend. This is a specialization with concrete parsing,
not a proof that arbitrary acceptance by the older verifier or Bitcoin Core
implies acceptance by this frontend.

| New module | Responsibility |
| --- | --- |
| `Encoding/BigEndian.lean` | Interpret nonnegative big-endian bytes and prove canonical payload length equals upstream `derLen`, including zero |
| `Encoding/PublicKey.lean` | Parse compressed, uncompressed, and hybrid envelopes; prove round trip, coordinate widths, header/parity conditions, and 33/65-byte length |
| `Encoding/DER.lean` | Parse strict DER signature structure with the final sighash byte; prove byte reconstruction, canonical payloads, and numeric length equality |
| `Encoding/ParsedCrypto.lean` | Require both parsed scalars in `[1, n-1]`; derive hash/key-length interfaces and membership in upstream `pairsD` |
| `Segwit/ParsedSoundness.lean` | Compose those results with all eight gates, the ordinary signature, actual selection trace, and P3 positional binding |

`parseSignature` checks the 9–73-byte envelope, sequence/integer markers, exact
lengths, nonnegative canonical integers, and exactly one trailing hash-type byte.
Syntax alone allows zero and oversized scalars; `Backend.verifyBytes` additionally
requires `0 < r,s < n`, with the concrete secp256k1 order. High S is not excluded.
All 256 hash-type bytes are retained, without an SIGHASH_ALL or defined-hash-type
premise. The parser rejects the empty signature; the adapter therefore returns
false for it. Core's DER check has an empty-signature exception, which allows a
deliberate failed CHECKSIG, not a successful signature. These syntax distinctions
follow the [BIP66 encoding rules](https://bips.dev/66/).

For each gate, `ParsedGate` identifies the same parsed opening, short signature,
and two key envelopes in all four backend calls. Parsing is deterministic, so
the two contexts cannot be associated with different parsed values for the same
bytes. The proved equation is
`derLen short.r + derLen short.s + 7 = limit`; scalar range checks then give
`(short.r, short.s) ∈ PQSB.pairsD n limit`. This connects the actual script byte
limit to upstream's numeric counting domain. It does not instantiate that
domain's security bounds or claim the four calls satisfy `ECV`.

`parsePublicKey` accepts headers 2/3 with 32-byte x, or 4/6/7 with 32-byte x and y.
Hybrid headers 6/7 must match y's low bit. This is an **envelope parser**: it does
not check field bounds, curve membership, or decompress a point. Those remain
backend obligations. Supporting hybrid encodings matters for the tested consensus
flags; this frontend intentionally does not impose compressed-only relay policy.
The corresponding concrete checks are in
[Core v26 point decoding](https://github.com/bitcoin/bitcoin/blob/v26.0/src/secp256k1/src/eckey_impl.h)
and [public-key verification](https://github.com/bitcoin/bitcoin/blob/v26.0/src/pubkey.cpp).

The backend hash returns `Fin 20 → UInt8`, and `List.ofFn` has proved length 20.
Successful verification requires a parsed key, so its 33/65-byte length is proved.
The top theorem therefore needs no external `hashSize` or `keyLength` proof
arguments. The hash implementation is still arbitrary, and the backend verifier
still receives a script suffix, parsed signature, and key envelope. Transaction
serialization, every accepted sighash mode, point interpretation, and the ECDSA
relation are not provided by P4. P5 below supplies serialization and the abstract
ECDSA-to-`ECV` connection. Exact suffixes are only one
part of [BIP143's digest construction](https://bips.dev/143/).

`python3 tests/encoding.py` adds 5,384 Lean checks: 2,716 DER cases compared with
the pinned Python parser, 2,376 key-envelope cases, four accepted full-script
fixtures, and 288 rejected mutations. The last two groups use synthetic hashes
and a context-sensitive signature allowlist, including intentionally invalid
curve points; they establish model non-vacuity, not ECDSA correctness.
Separately, 2,808 Core consensus checks cover 2,692 DER-oracle transactions and
116 real ECDSA positive/negative fixtures. The oracle uses an invalid key followed
by `CHECKSIG NOT` to isolate DER rejection, with the empty-signature exception
tested explicitly. Real fixtures include compressed, uncompressed and hybrid
keys, high S, invalid scalar ranges, and invalid points. All checks pass under
`VERIFY_ALL_PRE_TAPROOT`, without relay-policy flags. The real signatures use
SIGHASH_ALL; testing every hash-type byte for syntax does not verify its digest.
These finite checks do not prove parser completeness or Core-to-Lean equivalence.

All five new modules passed kernel replay; no new axioms, `sorry`, or
`native_decide` were used. P4 reduces open semantic interfaces. It does not
reduce Lean's kernel TCB or verify the remaining backend by typing it.

## Transaction messages and ECV

[`PQSBImprove.Segwit.ecv_full_script_sound`](PQSBImprove/Segwit/ECDSASoundness.lean)
is the P5 theorem. The arbitrary signature hook is replaced by an algorithm that
uses a supplied transaction context, builds a BIP143 preimage, hashes it, decodes
the key through an explicit point-decoding interface, and computes ECDSA's two
scalar multiplications and point addition. Its candidate-point and coordinate
checks are proved equivalent to upstream `PQSB.ECV`. No hypothesis says that
the new verifier is sound, and the implementation does not call `decide ECV`.

| New module | Responsibility |
| --- | --- |
| `Sighash/Serialization.lean` | Little-endian recovery/injectivity, CompactSize recovery/injectivity below `2^64`, and script framing |
| `Sighash/BIP143.lean` | All mode-dependent hash inputs, ten-field preimage assembly, untouched scriptCode, amount recovery, and full hash-type retention |
| `Sighash/Bounds.lean` | Size bounds for fixed generated scripts and suffixes, and the output-script serialization domain |
| `ECDSA/Scalars.lean` | Parsed integers cast to the scalar field with their original values, nonzero scalars, and equality to upstream's scalar-order constant |
| `ECDSA/Primality.lean` | Kernel-checked Lucas certificate for `scalarOrder.Prime` and upstream `secpQ.Prime` |
| `ECDSA/Verify.lean` | Explicit verification operations, equivalence to `ECV`, and high-S normalization equivalence under x-coordinate negation symmetry |
| `ECDSA/TransactionVerifier.lean` | Compose parsed signatures, BIP143 digests, point decoding, and ECDSA operations in the executable backend |
| `Segwit/ECDSASoundness.lean` | Derive all four `ECV` facts per gate and the ordinary signature while preserving actual selection, positional binding, and DER bounds |

The message model follows [BIP143](https://bips.dev/143/) and the pinned
[Core v26 witness-v0 branch](https://github.com/bitcoin/bitcoin/blob/v26.0/src/script/interpreter.cpp).
`NONE`, `SINGLE`, and `ANYONECANPAY` select their respective components;
undefined base modes use ALL's component selection while retaining the entire
original byte in the final four-byte field. Missing SINGLE outputs produce a
zero `hashOutputs` component, rather than the legacy constant-one digest.
Exact suffixes pass unchanged into scriptCode, including later separators.
All modes serialize the current outpoint, input amount, and sequence.
The proofs also recover the raw hash-type byte from the preimage, so changing
otherwise ignored flag bits still changes the preimage. This is not a claim
that the hash function cannot collide.

`Environment.message` interprets the 32 digest bytes as a big-endian integer,
then casts it into `ZMod scalarOrder`. Parsed r and s retain their original
integer values because their range checks precede casting. `verificationPoint`
computes `(y/s) • G + (r/s) • Q`; the proof relates this to upstream's
`s⁻¹ • (y • G + r • Q)`. Identity keys, zero scalars, identity candidate points,
and mismatched coordinates are rejected explicitly.

`ECVGate` keeps the same decoded A/B points in both contexts and the same parsed
opening/short scalars. Its four ECV facts use each signature's own hash-type byte;
neither signature is silently forced to SIGHASH_ALL. The ordinary signature uses
its own parsed byte at the final suffix. All P3 positional binding and P4 DER
constraints remain in the conclusion, with the same actual upstream pool run.

The concrete scalar-order prime is now proved, including its identity with
upstream `secpQ`. The 22 Lucas witnesses guide Mathlib's proof construction;
factor arithmetic and recursive prime claims are checked in Lean. The certificate
introduces no new axiom or native-decide dependency. This proves primality only:
it does not prove that a concrete point group has that order.

The P5 interpretation is explicit. `E` has `AddCommGroup` and
`Module (ZMod scalarOrder)` instances, with a decidable equality operation;
the generator, coordinate map, and `PublicKey → Option E` decoder are parameters.
These assumptions do not establish a secp256k1 group, its cardinality, cyclicity,
or generator order. P6 below supplies the concrete curve interpretation and
decoding proofs. Hash160/RIPEMD160 and SHA256d remain typed function parameters,
not verified hash implementations.

Core normalizes high S before its underlying secp256k1 verifier. Our main backend
checks the original parsed s; `verify_normalizeS` separately proves equal
acceptance when `xc (-U) = xc U`. P6 proves that symmetry for the concrete affine
coordinate map. The DER length bounds always refer to the original witness bytes.

The caller supplies `Environment.transaction`; only a valid input index is
enforced by its type. Its relationship to actual transaction bytes, the spent
output/amount, and the P2WSH script hash is unproved. Raw UInt32/UInt64 fields
represent serialization bits, not version or monetary validity. CompactSize's
numeric recovery has an explicit `< 2^64` domain; arbitrary mathematical output
scripts must satisfy `Transaction.Serializable`. The fixed PQSB script and every
gate/final suffix are proved shorter than 10,000 bytes from the existing key-size
bound; their CompactSize domain is derived, not assumed. Output value and script
recovery are proved under the transaction's serialization predicate.
Consensus resource limits and Core-to-Lean execution remain separate obligations.
This is a proof about the defined
message/verifier model, not an implication from arbitrary Core acceptance.

The [P5 record](../verification/p5.json) distinguishes proof, kernel replay, and
runtime evidence. `tests/sighash.py` compares 1,729 Lean serialization cases and
2,100 Core cases, including real signatures for all 256 hash-type bytes,
mode-sensitive mutations, missing outputs, separator suffixes, and input/output
pair permutation. Lean receives externally computed SHA256d values indexed by
their exact inputs; this tests byte construction, not SHA. `tests/ecdsa.py`
exhausts the toy group `ZMod 11` and exercises complete scripts with synthetic
groups/hashes through the actual new verifier, without a signature allowlist.
Neither toy group is asserted to be secp256k1.
The ECDSA suite has 14,949 requests: 14,641 exhaustive toy tuples, four complete
synthetic spends, 300 operand/ordinary-signature rejections, and four changed-message
rejections. Combined with the BIP143 suite, 16,678 new Lean requests and 2,100 new
Core checks pass with zero mismatches. The existing P1–P4 suites also pass.

## Concrete secp256k1 interpretation

P6 uses the curve `y^2 = x^3 + 7` over `ZMod p`, with `p`, the standard
generator coordinates, and the scalar order specified in
[Standards for Efficient Cryptography 2 (SEC 2), version 2.0, section 2.4.1](https://www.secg.org/sec2-v2.pdf).
The standard identifies the parameters; its stated cofactor is not used as a
proof assumption. The coordinate-field prime is identified with upstream
`PQSB.secpP` and proved using 22 explicit Lucas witnesses, checked by Lean.

[`Curve/Point.lean`](PQSBImprove/Curve/Point.lean) instantiates pinned Mathlib's
affine Weierstrass points and proved group law. It proves nonsingularity of every
solution of this equation, constructs the standard nonzero generator, and defines
the ECDSA x-coordinate by taking the coordinate-field representative and reducing
it modulo the scalar order. Infinity has coordinate zero in the total map, but
verification rejects it explicitly. Negation preserves the x-coordinate, so
high-S normalization equivalence now holds for this actual map.

[`Curve/GeneratorOrder.lean`](PQSBImprove/Curve/GeneratorOrder.lean) checks
`scalarOrder • generator = 0` by kernel reduction of Mathlib's binary scalar
multiplication. Scalar primality and the generator's nonzero proof then give
`addOrderOf generator = scalarOrder`. No external scalar-multiplication result,
native decision axiom, or assumed generator-order certificate is used.

[`Curve/Cardinality.lean`](PQSBImprove/Curve/Cardinality.lean) proves the full
point group has exactly `scalarOrder` elements. Each x has at most two y values,
so the count is at most `2*p + 1 < 3*scalarOrder`. The generator's order divides
that count, leaving cofactors one or two. A checked modular-power obstruction
shows that `x^3 = -7` has no solution, excluding nonzero two-torsion; Cauchy's
theorem then excludes cofactor two. This proves cofactor one without assuming
SEC 2's assertion or a Hasse bound. Every point is annihilated by the scalar
order, which constructs the concrete `Module (ZMod scalarOrder) Point` instance.
Its scalar action is binary natural multiplication by the scalar's canonical
value. The noncomputable finite enumeration is used only for proofs.

[`Curve/Decode.lean`](PQSBImprove/Curve/Decode.lean) decodes compressed,
uncompressed, and hybrid key envelopes. It checks the original x/y integers are
below p, rather than silently reducing out-of-range encodings. Compressed keys
use modular exponentiation to construct a square-root candidate; the decoder
checks the resulting square, range, and requested parity before accepting.
Full/hybrid keys retain the exact supplied y coordinate, including hybrid parity.
The soundness theorem proves exact coordinate interpretation and curve membership
even for directly constructed malformed envelopes.
[`Curve/DecodeProofs.lean`](PQSBImprove/Curve/DecodeProofs.lean) proves the
candidate construction recovers every valid compressed point using finite-field
Fermat and parity. The decoder therefore has a universal soundness/completeness
equivalence for valid coordinates matching an envelope. Accepted coordinates lift
to a nonzero nonsingular affine point with the same coordinates. This is
completeness against the defined encoding specification, not a proof that the
Core C parser implements that specification.

[`Curve/Soundness.lean`](PQSBImprove/Curve/Soundness.lean) fixes the generator,
coordinate map, decoder, and group operations. It proves the standard generator
gives a bijection from scalars to points, using upstream `smul_gen_injective` and
the proved cardinality. This is not a discrete-log algorithm. Only typed hashes
and the transaction context remain parameters of `Curve.environment`.

[`Segwit.secp256k1_full_script_sound`](PQSBImprove/Segwit/CurveSoundness.lean)
instantiates the complete P5 conclusion with that environment. All 32 gate ECV
facts and the ordinary signature now refer to concrete secp256k1 points; the
same theorem retains parsed integer ranges, DER bounds, exact suffix/hash-type
messages, 44-item witness, and positional commitment binding. Direct
`Curve.verify` operates on scalar-field values, so integer inputs cast to that
helper reduce modulo the scalar order. Rejection of out-of-range original
integers belongs to the byte frontend and the complete-script theorem.

This closes the curve interpretation needed by the ECV backend. It does not yet
construct upstream `PQSB.CurveData`: reduced-x fiber sets and their counting
bounds, special-coordinate/threshold facts, and their use in the security proof
remain uninstantiated. Hash algorithms, raw transaction/UTXO and P2WSH binding,
Core implementation correspondence, and complete security composition remain open.
There are no caller-supplied curve validity, curve order, generator order,
decoder correctness, or verifier-soundness premises in the new top theorem.

`python3 tests/curve.py` passes 3,773 Lean requests: 3,305 serialized keys, 140
direct malformed envelopes, 168 concrete curve ECDSA cases (each also checks
normalized S), and 160 DER/range frontend cases. A temporary C wrapper links the
pinned native library and independently compares all 3,305 key-parser results
and 160 signature results. Another 152 Core transaction fixtures cover actual
signature integration. All have zero mismatches. Cases include strict field
bounds, all headers, nonresidues, high S, zero/out-of-range scalars, infinity,
negated keys, and deliberately constructed candidates whose x-coordinate exceeds
the scalar order. The scalar helper intentionally reduces integer casts; the
byte frontend rejects out-of-range encoded scalars. Native verification explicitly
normalizes high S, as Core does.

The 759-theorem extension audit and all eight new module kernel replays pass.
Existing ECDSA, BIP143, and encoding regressions also pass. The
[P6 record](../verification/p6.json) preserves exact counts and source hashes.
The new tests exercise real curve arithmetic with supplied messages; they do not
verify SHA/RIPEMD, universally relate Core to Lean, or replace the group-order
proof. Complete PQSB runtime fixtures remain synthetic. Module replays still use
imported environments, and the kernel TCB is unchanged.

## Raw transaction soundness and counting

P7's top theorem is
[`Transaction.concrete_spend_counted`](PQSBImprove/Transaction/CountingSoundness.lean).
Its acceptance premise is the executable `verifyConcrete` checker on raw bytes,
an input index, and a supplied UTXO snapshot. It does not assume Core acceptance,
a caller-chosen BIP143 amount, correct verifier behavior, or the desired conclusion.

The proof chain is:

1. `Transaction.decode_iff_serialization` proves that successful
   decoding is exactly well-formed canonical serialization. `decode_bytes` and
   `serialization_injective` prove completeness and uniqueness. Noncanonical
   CompactSize, unknown witness flags, superfluous empty witness serialization,
   truncation, and trailing bytes are rejected by the reference parser.
2. `Transaction.Context` proves complete 36-byte outpoint matching. `Prepared`
   derives the amount from that coin, input and witness from the same decoded
   transaction/index, and the BIP143 transaction projection from those bytes.
   The snapshot is a list with first-match lookup: its authenticity, uniqueness,
   and unspentness are not established by this local spending theorem.
3. `Transaction.Witness` proves wire-order reversal and last-element witness-script
   extraction, empty native scriptSig, exact P2WSH locking-program matching, and
   envelope limits. Equality of script hashes yields either equality of the
   scripts or an explicit SHA256 collision; global hash injectivity is never used.
4. `Hash` defines executable SHA256, SHA256d, RIPEMD160, HASH160 and script hashes.
   Padding, endian conversion, block partitioning, SHA schedule recurrence, round
   and block traces, and digest widths have kernel proofs. The raw transaction
   size and script/witness limits imply the standard hash length domains used by
   the spending path. These are reference-algorithm proofs, not a universal
   equivalence theorem for Core's optimized native implementations.
5. `WitnessTrace.Valid` retains the full P6 conclusion on one common trace:
   selection execution, actual frames, all 33 concrete ECV checks, scalar ranges,
   DER bounds, separator contexts, ordinary signature, and original witness binding.
   `Segwit.Resources` proves exactly 201 non-push opcodes and a 188-item positive
   growth budget. Every successful prefix from 44 bounded witness items has at
   most 232 stack items, with all item lengths at most 520 bytes.
6. The lock's `ReferenceOpening` values fix strict parsed scalar ranges, the
   upstream special r coordinate, and SIGHASH_ALL. Indexed selection runs over
   `Fin 113`, so repeated commitment values do not require a `Nodup` hypothesis.
   Opening/tag authentication either identifies the selected reference bytes and
   SHA256 tags, or exposes an explicit HASH160/RIPEMD160 collision. Short signatures
   retain their own original hash-type bytes; they are not restricted to ALL.
7. `Curve.Fibers` proves the concrete two/four reduced-x fibers and threshold
   facts. `Curve.Counting` instantiates upstream Lemma 1 and the tagged theorem.
   The actual nine-message tuple belongs to their predicate for the same frames,
   original indices, and separator contexts. No curve-counting premise is supplied
   by the caller.

`WitnessTrace.PriorOutcome` quantifies over arbitrary fixed prior opening/tag
sets. It either exhibits an undisclosed original occurrence or gives membership
in a union over the prior set's eight-element subsets, with the corresponding
cardinality bound. When at most eight openings were disclosed, injectivity forces
the selected opening set to equal the prior set. A coarse arrangement count is
`8! * 3! = 241920` for eight openings and three tags; the paper's preferred
multiplicity one is not assumed universally. Conditional integer certificates
give 46/54/62/70-bit counting bounds for this coarse count and independent uniform
field challenges. They are not concrete-SHA or adaptive-forgery security levels.

`Sighash.Separation` proves that all nine actual script contexts are different
and that the `(gate context, hash-type byte)` pairs inject into BIP143 preimage
bytes, even across different transactions and component hash functions for the
script/hash-type recovery facts. This does not prove that their hash outputs are
different or independent. `Curve.DigestSampling` proves the exact one/two fibers
of uniform 256-bit words reduced modulo the scalar order. For any event on nine
independent words, its probability differs from the uniform-field experiment by
at most `9 * (2^256 - n) / 2^256 < 2^-123`. This is a finite sampling theorem;
concrete SHA256 output uniformity is not assumed or proved by it.

The selected-set conclusion and every count hold with the alternative hash-type
tables fixed. Those tables depend on the transaction. Turning this into a security
bound requires an oracle/query argument, including the distribution of 256-bit
digests reduced modulo the scalar order. Prior index knowledge is also stronger
than value reuse: duplicate roots or colliding intermediates can let upstream's
value-based hash-chain malleability relation reuse a value at another occurrence.
P8 below supplies this deterministic reduction with explicit duplicate-secret and
SHA256-collision cases. Their security probabilities remain separate obligations.

The [P7 record](../verification/p7.json) records exact proof, audit, replay, and
test evidence. Native hash/parser/spending comparisons are finite validation.
Neither these tests nor the universal reference-model theorems prove the
Core C++/libsecp256k1 or Python-generator correspondence.

The complete imported P7 axiom audit covers 1,166 theorem constants. All 24 new
proof modules pass individual `leanchecker` replays. The optional namespace-wide
batch command crashed in the checker's native name lookup, including retries
with one worker and a larger stack; this is recorded as a failed tool run, not a
passing proof check. The umbrella module only imports the individually checked
modules. Normal builds and the full axiom audit pass without disabling checks.

Validation includes 2,164 Lean hash checks, 514 padding checks, 2,164 native hash
comparisons, 2,277 transaction/spending Lean requests, 1,237 native parser
comparisons, and 810 concrete native-P2WSH comparisons, all with zero mismatches.
The P2WSH cases cover every hash-type byte and use the concrete Lean hash/curve
implementations; they are distinct from a complete honest PQSB signing fixture.
The parser oracle uses flags zero and the dedicated deserialize/index/size error
code, ignoring the script Boolean; the spending oracle uses
`VERIFY_ALL_PRE_TAPROOT` without relay-policy flags.
`tests/transactions.py` builds the `TransactionRunner` executable for reproducible
native execution; its speedup changes only the test execution path.

## Source generation and upstream composition

P8's source-shaped `Generator.Source` independently models the fixed schedule's
label/depth bookkeeping, commitment loading, Script-number/push encoding, and
gate emission. It does not import the existing construction's opcode tables.
`Generator.script_eq_fullBytes` proves that for every 113-element typed commitment
pool, every public key of at most 75 bytes, and each supported first limit,
this generator returns exactly the previously verified full script.
`generated_decodes` connects its output to the proved parser.

`tests/source_generator.py` extracts the pinned `events`, `script_of`, `push`,
`num` and `encode_num` functions in place. Its symbolic instrumentation checks
304 templates (four limits times 76 key lengths), each containing 113 opaque
commitment holes. It also checks 256 numeric values, 24 concrete scripts and
286 Lean requests, with zero mismatches. Source-file and normalized AST hashes
are recorded. This strengthens external source correspondence without claiming
a verified Python frontend, runtime or native compiler.

`Transaction.verifyGenerated_eq_concrete` connects the source-generated raw-byte
checker to the P7 checker. `generated_spend_released_sound` retains the same prepared
transaction, witness, execution trace and collision cases. The following modules
extend that same trace toward the security game:

| Module | Proved connection |
| --- | --- |
| `Segwit.Knowledge` | Value knowledge becomes occurrence knowledge, or an explicit selected duplicate secret or SHA256 tag collision; no global byte injectivity is assumed. |
| `Security.HashChain` | Concrete HASH160/tag operations equal the pinned upstream commit, honest value and opening checks. Literal upstream derivability implies the actual witness values are known from honest prior requests. |
| `Security.Payload` | The actual eight frame openings and three witness tags form one eleven-component upstream payload. Verification is equivalent to the checked hashes and accepted indexed arrangement; malleability membership is equivalent to verification plus derivability of those same bytes. |
| `Security.Release` | An authenticated actual payload equals the reference payload at its own selected indices. Its released transcript is honest, with disjoint sets of 8 openings and 3 tags. |
| `Transaction.KnowledgeSoundness`, `UpstreamSoundness` and `ReleasedSoundness` | Raw accepted spending bytes imply the full execution facts plus the literal base payload, and for any honest prior transcript, either nonderivability or the precise prior-count/duplicate/collision outcome. The authenticated branch carries the same actual payload's honest release. |

The secret sampler is arbitrary in these deterministic statements. There is no
uniform sampler on infinite byte lists, and no substitution of an assumed base
security theorem for the required proof. The nonderivable event must still be
bounded in an appropriate hash-chain experiment. The existing upstream API uses
one common output type for every chain link, whereas the concrete two-link path
has 32-byte SHA256 intermediates and 20-byte RIPEMD160 commitments. A uniform
sampler on a union of those ranges does not implement either actual query type.
The probability model must address this difference explicitly.

`Curve.WordCounting` lifts the earlier scalar-reduction fiber results to finite
word-event probabilities, including weighted mixtures and arbitrary dependence
within the alternative table. `Security.FixedQueries` proves the exact bijection
between one uniform table on `(Fin 9 × UInt8)` and the product of its non-ALL
answers and nine ALL answers. Conditional and total probability identities
preserve shared contexts between adjacent gates. The 2,304 distinct actual
BIP143 preimages give a bijective relabeling of that experiment. The resulting
prior-count bound is `count / n^9 + reductionBias`, where
`reductionBias < 2^-123`.

This experiment fixes the component hashes, transaction, pool, public key and
prior sets before sampling the table. It does not cover adaptive transaction
choice, previously answered ALL queries, component hashes from the same oracle,
or SHA256d's two-stage use of SHA256. A uniform table is an ideal security model,
not a property proved of concrete SHA256 outputs.

The production signer's source exposes additional concrete obligations:

- `p2wsh.Lock.generate` samples one offset in each of 113 permuted, separated
  cells. Its `spread` is between `2^244` and `2^245`; it is not a uniform scalar
  over `2^256` possibilities. Commitment collisions cause setup to raise an
  error, so conditioning on successful setup is a separate distribution step.
- The production loops enumerate sequence/locktime candidates. The Python loop,
  accelerated solver and optional first-arriving hybrid search are not the
  uniform nonce vector in `Introspection.Script.Basic`.
- The four covered levels use an arrangement cap of one. `assign` checks the
  first plan's arrangement count and `witness` checks it again. This cap does
  not bound nonce-search retries. Proving the source enumerator and first-found
  selection law is required for complete signer simulation. P9 below proves the
  source-shaped capped enumerator sound, making multiplicity one available when
  that check passes on an actual accepted release.
- The ordinary signature uses deterministic RFC6979/HMAC nonce generation.
  Its source behavior and the complete signing distribution are additional
  inputs to `Simulatable`; finite signing fixtures do not discharge them.

The [P8 record](../verification/p8.json) separates universal Lean theorems,
external symbolic-source checks, and the still-open composition obligations.
Its complete imported extension audit covers 1,429 theorem constants, with only
the three standard axioms. All 12 new proof modules pass individual kernel replays.
The two pinned upstream packages remain unmodified.

## Generated keys and heterogeneous security

P9 removes arbitrary reference-opening inputs from the new top theorem.
`Generator.KeyMaterial` follows the source formulas for `L`, `lo`, `hi`, `width`
and `spread`, and proves range, low-S constraints, distinct cells, and both
circular gaps exceeding `2L` for every distinct pair of the 226 signed scalars.
The exact spread satisfies `2^244 <= spread < 2^245`; no sampled scalar is modeled
as an unrestricted uniform 256-bit value.

`Generator.ReferenceKeys` proves fixed-width big-endian recovery and strict DER
parser/encoder roundtrip. Each generated opening has the actual special r,
in-range s and SIGHASH_ALL byte, with length 60. Its SHA256 tag has length 32
and its commitment length 20. Parser determinism and scalar injectivity prove
that all 113 opening byte strings are distinct. This rules out the P8
`SelectedDuplicateSecret` branch for these keys without any hash assumption.

`Transaction.QueryBridge` defines the concrete 2,304-entry table before scalar
reduction and proves that its canonical coordinates are the actual ECV messages.
Changing the unused ALL slot of each alternative table does not change the
relaxed predicate. Thus actual prior-count membership is exactly membership of
the concrete table in the event bounded by `Security.FixedQueries`.
`QuerySoundness` preserves every P8 raw-byte/trace/release/collision fact while
adding this identification. `GeneratedKeySoundness.generated_key_spend_sound`
instantiates it with the generated reference keys and eliminates duplicate secrets.
The ordinary public key remains a byte input checked by the concrete verifier;
the ordinary signing algorithm is not proved simulated by this result.

`Generator.ArrangementSearch` models the source's recursive `found` counter,
pool removal, saved tag ranks, witness-number updates, and early C/B/A checks.
The generic cutoff theorem gives `min(cap+1, found+leafCount)`. Every upstream
accepted arrangement reaches a distinct leaf label; duplicate candidate-list
entries may increase the count but cannot hide an arrangement. Therefore a
returned count at most `cap` bounds `tagArrangementCount` by `cap`. For the actual
accepted 8/3 release, passing cap one proves count exactly one. The proof does
not assume that every counted leaf is valid or that Python execution is verified;
coverage of every valid arrangement is enough for this sound upper bound.

`Transaction.sourcePayloadCap_priorCount` connects that executable source-shaped
cap to the prior-count expression on the payload's own selected indices.
`sourcePayloadCap_query_bound` yields the ideal query bound with multiplicity one.
The separate `Generator.ArrangementCertificate` wraps upstream's already-proved
exhaustive search and certifies the same property. Its kernel examples accept the
existing one-arrangement vector and reject an existing two-arrangement vector.
These are explicit release-side checks; raw spending acceptance alone does not
assert cap one. The integer certificates give conditional fixed-query bounds
`< 2^-63/71/79/87 + 2^-123` at the four covered limits, respectively. They are
not newly established adaptive or quantum security levels.

`Security.TypedHashChain` retains exact byte lengths in a finite item type,
separate 256-bit and 160-bit output types, and algorithm-specific uniform response
samplers. RIPEMD queries include malformed tag lengths; accepted non-32-byte
tags produce explicit RIPEMD collisions against reference tags. The deterministic
embedding agrees with literal upstream commitment and opening verification.
A support argument proves that no faithful lifted-table distribution equals the
upstream homogeneous uniform-table experiment; direct theorem substitution would
be invalid.

`Security.KeySampling` constructs the ideal secret sampler from an arbitrary
cell-permutation distribution followed by fresh independent uniform offsets.
It proves the literal upstream `GuessBound` at `1/spread` even conditioned on
all other exact secret bytes. This is stronger than an unconditional point bound.
Every supported vector is a generated reference vector, so duplicate-secret
probability is exactly zero. No uniformity assumption on the permutation is
needed. Python RNG behavior and conditioning on successful setup remain separate.

`Security.HeterogeneousBounds` bounds honest-chain collision probability using
separate birthday terms `choose(N,2) * (2^-256 + 2^-160)`, for fixed distinct
secrets. It connects this property to literal upstream `ChainDistinct` under the
faithful embedding and handles independent secret sampling. Its adaptive fresh
query lemma charges `N/2^256` for SHA queries and `N/2^160` for RIPEMD queries
against fixed targets. Secret-derived targets require the additional conditioning
and resampling reduction; this lemma is not itself the full forgery bound.
`Security.GeneratedChain` composes the distinct generated-key sampler with the
heterogeneous tables, removes the duplicate-secret term exactly, and bounds the
unconditional duplicate-commitment setup-abort event. It does not condition away
setup failures or claim security for repeated key-generation attempts.

The typed oracle domain in these modules contains byte strings of at most 520
bytes, covering every Script-consumed item. A general adversary may make longer
oracle queries. Extending the game or reducing those outside-domain queries is
an explicit obligation. Concrete hash outputs are not proved random, and the
independent ideal tables do not silently replace concrete SHA256/RIPEMD160.

Finite source validation includes 64 controlled-entropy generation batches
(7,232 source scalars), 665 distinct cell/offset comparisons, 666 Lean requests,
and four original Python setup checks, all with zero mismatches. The tests call
the pinned source in place and compare its DER output with the Lean encoder.
They do not prove the entropy source or setup-conditioning law. Arrangement
validation compares 52 candidate-list fixtures at four caps against extracted
original Python: all 208 comparisons pass. The complete imported P9 audit covers
1,665 theorem constants with only the standard axioms; all 11 new proof modules
pass individual kernel replays. The [P9 record](../verification/p9.json) separates
these checks from the proofs and preserves every earlier milestone record.

## Adaptive byte-query and hash-chain reductions

P10 proves a complete **classical base hash-chain game bound**, using the pinned
upstream `HashChain.scheme`, adversary trees, honest requests, and `wins` predicate.
For 113 generated secrets and a worst-case budget of Q oracle queries, the bound is

```text
(Q + 1) * 113 * (1/spread + 2/2^256 + 1/2^160)
  + choose(113, 2) * (1/2^256 + 1/2^160).
```

`Security.HeterogeneousSecurity.generated_advantage_le` combines hidden-root,
hidden-link, and both second-preimage reductions under independent SHA256 and
RIPEMD160 ideal tables. Targets are the actual secret-dependent honest chain
values, not independent fixed targets supplied as a hypothesis. Two-stage
conditioning freezes the appropriate honest cells before applying the dependent
fresh-query theorem. The generated-key support proof removes duplicate secrets;
honest-chain collisions are charged rather than conditioned away. This is the
unconditional ideal setup experiment, not the law of production retries or
setup conditioned on acceptance.

`Security.OracleDomains` proves exact query relabeling and simulation of independent
outside-domain cells as private adversary randomness. `Security.ByteOracleDomains`
partitions both algorithms' actual byte inputs for any finite maximum length
B >= 520, retaining the 32-byte and 20-byte output ranges. It preserves full
request transcripts, verification, malleability, winning events and query budgets.
The resulting hash-chain bound is uniform in B. There is no claim that an infinite
uniform table has been sampled, or that honest operations using outside cells
are automatically covered by this restriction argument.

The separate digest-query reduction now has an actual byte-input interface:

- `Sighash.NonceSeparation` recovers sequence/locktime fields and proves the bounded
  source schedule injective across attempts, gates and hash types. Its counterexamples
  show why the accelerated unbounded counter cannot inherit that result indefinitely.
- `Sighash.ContextBinding` connects equal ALL preimages to every hash type, with
  explicit component-hash collision or duplicate-input alternatives. A checked
  duplicate-input counterexample proves the selected-index restriction matters.
- `Security.TransactionBlocks` identifies blocks by their actual nine ALL preimages,
  merges equal blocks, and proves different coordinates have different byte inputs.
  Its full input-domain bijection preserves repeated non-ALL bytes as shared cells.
  Arbitrary adaptive mixed ALL/non-ALL clients have exact output and query-observation
  simulations, without increased query budgets. The bounded nonce family needs no
  collision or duplicate-input hypothesis for representative preservation.
- `Security.CandidateCompletion` appends one discarded canonical-coordinate probe
  to a returned candidate and proves a `(Q + 1) * charge` bound without assuming the
  candidate was previously queried. The full original result is preserved. The
  extra query tracks the whole-block bad event in the proof; it does not implement
  the real verifier's nine digest evaluations with one query.
- `Transaction.BlockSoundness` identifies the accepted raw-spend table's counted
  event with that exact block event. It retains the full `RawSpendResult` and
  generated-key collision/nonderivability alternatives. This applies to a context
  represented in the named family; membership of every possible attacker output
  in a particular nonce family is not asserted.

These digest bounds fix the finite context family, component-hash function and
prior disclosure sets before sampling the independent top-level digest table.
The original client may select family members adaptively. Arbitrary partial
initial caches, prior sets selected from the sampled ALL answers, the real
first-found signer distribution, and component hashes obtained from the same
SHA256d oracle are not silently declared independent. Concrete SHA256d is not
proved to be a random oracle. The base-game theorem and digest-event theorem
therefore do not yet constitute full PQSB unforgeability.

All 17 new modules pass individual kernel replay; the complete imported audit
covers 2,021 theorem constants using only the three standard axioms. The
[P10 record](../verification/p10.json) records individual kernel replays,
namespace axiom audits, exact source hashes and these remaining boundaries.
No new axiom, `sorry`, `native_decide`, or disabled kernel check is used.

## Source signing and shared-hash refinements

P11 keeps upstream code and proofs at the same unmodified submodule commit.
The new modules are our independent refinements; their source-shaped algorithms
are not attributed to us as new protocol constructions. The finite Python checks
extract the original methods from the pinned checkout in place.

- `Generator.UniqueSigning` proves uniqueness among all 226 generated signed
  scalars for each supported digest pair. Integer subtraction, reduction modulo
  the scalar order, positive-before-negative sign testing and the exact DER-length
  lower bound are retained.
- `Generator.SourceMatches` models the sorted signed table, `bisect_left`, the
  signed probes `i-1`, `i`, `0`, `last`, range guards and insertion-order duplicate
  removal. All passing generated candidates occur among those probes; the final
  list contains at most one candidate. This proves the mathematical lookup, not
  the implementation of Python sorting or bisect.
- `Generator.SigningSearch` proves soundness, completeness and first-success
  order of the assignment DFS for its explicit callback. Generated per-position
  uniqueness makes any successful vector unique for the same digest pairs.
- `Generator.TagPlanning` proves both directions between the fixed eleven-step
  `follow` and upstream `TagAccepts`, recovering exact witness numbers and the
  final pool. Its source-shaped tag search retains A/B pool order and the four
  optimized C masks. `plan` checks the arrangement cap **after** the first tag
  solution; failing that cap does not search later tag solutions. Successful
  cap-one plans have exactly one arrangement. Completeness over arbitrary accepted
  C tags still requires proving coverage by the optimized four-mask enumeration;
  the current branch-completeness theorem states actual candidate membership.
- `Generator.TransactionSearch` proves cached digest evaluation, early empty-row
  rejection and original-position assignment equivalent to the direct eight-row
  DFS. The source order evaluates the shortest signature limits first. All
  attempts, including failed ones, use at most nine distinct digest calls.
  `sourceTry_sound` instantiates the real candidate lookup and first-plan callback.
- `Generator.SourceItems` preserves the exact integer/modular arithmetic and
  zero-public-key rejection of `predicate.items` and `items_ok`. Nonzero scalar
  keys correspond to nonzero concrete secp256k1 points; all four ECV checks hold
  for the source's actual sign and folded scalar. For one fixed passing
  digest difference there are exactly two excluded scalar translations. This
  does not assert independence across eight adjacent pairs, a conditional success
  distribution for 256-bit digests, or a signing simulation loss of one.
- `Security.DerivableIndices` recovers each opening/tag's own original index from
  literal HashChain derivability under an honest release and injective terminal
  commitments. `Transaction.OracleSoundness` and `OracleDisclosure` use one
  consistent SHA256/RIPEMD160 function pair throughout hashes, script binding,
  digests and commitments, and specialize exactly to the concrete raw checker.
  The conclusion preserves the entire accepted trace and gives a nonderivable
  literal payload, noninjective setup, an explicit hash collision, or the counted
  event. It does not assume the target forgery bound.
- `Security.IteratedHash` and `DoubleHashCandidates` factor one finite SHA table
  over the actual disjoint outer BIP143 bytes and 32-byte inner inputs. Composing
  its two layers gives a returned-candidate bound
  `(Q+1)*charge + choose(card FullInput, 2)/2^256` for a fixed family and prior.
  The decoder is the actual big-endian 256-bit interpretation. Exact two-call
  routing preserves the client result and digest-query transcript, with at most
  `2Q` SHA accesses. The birthday term covers the whole future input family and
  can be vacuous for very large families. A separate adaptive visited-cache
  birthday bound is not substituted into it without a same-execution coupling.

The SHA result still fixes the component-hash function and transaction family
before sampling. Direct prior queries to inner SHA addresses, adaptively formed
component hashes and the same oracle used by commitments require further joint
simulation. The full-first-layer-exposure variant allows dependence on that
layer, but does not discharge these remaining boundaries.

The source correspondence checks cover 264 assignment cases and 288 transaction
candidate cases, with exact outputs and digest-miss order and zero mismatches.
Controlled callbacks isolate those algorithms; they do not validate production
tag selection, cryptographic operations, entropy or the first-found distribution.
All 11 new modules pass individual kernel replay, and the complete imported audit
covers 2,357 theorem constants using only the three standard axioms.
The [P11 record](../verification/p11.json) records exact source hashes, individual
kernel replays, audit results and remaining obligations. Complete protocol
soundness and quantum unforgeability are not claimed.

## Exact signing support and lazy SHA simulation

P12 adds independent proof extensions over the same pinned, unmodified upstream.
The algorithms refined here remain upstream's work. Our contributions are the
Lean models, correspondence lemmas and checked counting/reduction proofs.

- `Generator.TagPlanningCompleteness` proves coverage of all accepted C tags by
  the four source masks. `solveTags` succeeds exactly when some tag plan accepts.
  This does not replace the actual first plan with a later cap-valid plan:
  the source still rejects when its first plan exceeds the cap.
- `Generator.NearKeys` proves the source prefix-width arithmetic and no false
  negatives for the modular prefilter, including wraparound and unsigned words
  above the scalar order. `NonceSearch` connects the prefilter, candidate search,
  exact tag callback and zero-key filter; it preserves bounded first-success
  position, consumed attempts and exhaustion. Its consumed blocks are logical
  attempt records, not the mutable Python transaction or a SHA query log.
- `Generator.SigningFibers` counts all nine scalar digest coordinates jointly.
  Adjacent differences plus a shared translation form an explicit bijection;
  rejecting zero A/B keys removes at most sixteen translations. There is no
  independence assumption between the eight adjacent pairs.
  `SigningWordFibers` lifts this to the original 256-bit words. Writing
  `n` for the scalar order and `e = 2^256 - n`, the common bounds are
  `(n-16)*P` and `(n+511*e)*P`, where `P` is the product of the eight exact
  signed-window sizes. The correction factor is proved smaller than `1+2^-117`.
- `Generator.SigningSupport` proves exact output equivalence between
  `checkedAttempt` and these word fibers restricted to distinct entries and the
  actual first-plan cap-one gate. Signs, original words and the full selected
  vector are retained. Success is exactly membership in the accepted union.
  The conditional assignment count bound now applies to this exact source gate.
- `Security.FirstSuccess` proves event/exhaustion formulas and the full indexed
  law for a fixed scan of a fresh uniform table. `OrderedTable` restricts any
  fixed injective cell map without assuming independent overlapping pairs;
  `NonceSearch.table_search_law` specializes it to the actual distinct ALL
  preimages of the bounded nonce schedule. The family and component hash are
  fixed before sampling. Predictable nonce prequeries or adaptive setup do not
  satisfy this fresh-table premise automatically. The ratio theorem uses
  ENNReal's zero-denominator convention; it does not condition on a null event.
- `Security.FiberSimulation` proves a general all-event density inequality from
  explicit finite fiber bounds. It retains the label and complete fiber value.
  This generic lemma does not itself instantiate the literal upstream
  `Simulatable` request tree or prove a protocol bound.
- `Security.LazyDoubleHash`, `LazyDoubleHashBounds` and `LazyDoubleHashFlat` prove
  a same-execution lazy simulation for arbitrary adaptive queries to both hash
  layers. Bad events include a new first-layer response hitting an existing
  owner or a previously queried second-layer address. For `q` raw queries the
  probability is at most `q*(q-1)/(2*2^256)`. The ideal execution is represented
  by a fresh independent flat table plus private simulation randomness; the
  complete returned result is preserved, including recorded transcripts.
- `Security.ByteDoubleHash` partitions every bounded raw-byte domain into
  exactly 32-byte addresses and all other inputs. It derives the preceding
  reduction for arbitrary raw byte clients, including component-hash accesses,
  with exact two-SHA digest routing and at most `2Q` raw calls for `Q` mixed
  raw/digest operations. It does not declare adaptive component hashes fixed
  independently of the flat table.
- `Security.WitnessLocality` transfers the same accepted witness and its exact
  counting event using only 25 digest cells: nine canonical cells and the two
  actual short-signature cells for each of eight frames. It retains signature
  types, points, original indices and explicit collision branches. Completing
  this query list preserves the client output and adds at most 50 raw SHA
  calls, including repeated inputs. `Security.FlatAgreement` derives all 25
  agreements from those actual receipts and the final good simulation cache;
  the same completed execution reaches the counted `Hit`. It proves at most
  `Q+50` raw/flat calls and failure at most `(Q+50)*(Q+49)/(2*2^256)`.
  Output-derived request coverage, charged component/metadata computations and
  representative preservation remain explicit. The adaptive counted-event
  probability and full game composition remain open.
- `Sighash.CanonicalFields` gives finite, hash-independent labels for canonical
  ALL messages, exact actual-context specialization, unique `(fields, gate)`
  cells and separation from every non-ALL message. This holds for a fixed
  pool/first limit/public key. It does not recover all alternative messages from
  the opaque ALL fields or resolve duplicate-input/component-collision cases.

All sixteen new modules pass individual kernel replay. The full root import and
namespace axiom audit are recorded with exact source hashes in the
[P12 record](../verification/p12.json). No new logical axiom, `sorry`,
`native_decide`, or kernel bypass is used. Existing historical records are kept.

The remaining composition must account for adversarial prequeries, actual prior
disclosures, hash-dependent contexts/setup and the literal simulator's request
budget. Uniform assignment counting is not yet a complete signer simulation.
The finite fresh-table results do not silently justify setup-abort conditioning,
unbounded search, mutable Python state, incremental hashlib execution, RFC6979
witness construction, native Core correspondence, or quantum-query security.
Concrete SHA256 is not proved to be a random oracle. Full protocol soundness
remains open.

## Literal signing simulation with general payloads

P13 instantiates both fields of the pinned upstream `Construction.Simulatable`
interface, rather than assuming a simulation premise. The source search has an
explicit guard: its key bytes must have a generated representation, its public
commitments must match the same literal hash oracle, and terminal commitments
must be injective. Off-guard searches return `none`; on-guard output is exactly
the source attempt for every generated representation of the same bytes.
The simulator still returns legal complete requests for every oracle and key.
`Security.GuardedSetup` proves that under the literal ideal generated-key
experiment this guard fails exactly on terminal commitment collisions. For any
full subsequent computation it charges at most
`choose(113,2)*(2^-256 + 2^-160)` without conditioning the setup distribution.
The source attempt is preserved on the good branch. Production RNG/runtime
correspondence and composition with the shared raw hash game remain separate.

- `Generator.ArrangementExact` proves that distinct candidate lists enumerate
  every accepted outcome exactly once. With exactly eight opening candidates,
  the source counter equals `min(cap+1, tagArrangementCount)` for every cap.
  `SigningInhabited` uses the pinned upstream example and unique tag solution
  to prove that the actual first-plan cap-one assignment family is nonempty.
- `Generator.SigningSimulation` proves all-event density for the entire
  accepted signed assignment and nine original 256-bit words. Exact source
  support identifies conditional uniform words with uniform accepted pairs.
  Positive success and an undivided event inequality are proved explicitly.
  `SigningFirstSuccess` transports this to bounded first success, including
  the actual fixed nonce-family byte cells. These tables must be fresh and
  fixed independently; predictable adversarial prequeries are not covered by
  the fresh-table theorem.
- `Security.ConstructionRequests` constructs the actual eight depth-zero and
  three depth-one requests, collecting the signing oracle's replies and exact
  transcript. It is total even off guard, with no direct hash queries. A failed
  first plan uses a total fallback for requests without becoming source-valid.
- `Security.DisclosedFibers` proves that the full accepted word fiber depends
  only on the eight selected root scalars. Exact DER parsing of actual replies
  recovers those values. The simulator pre-samples a finite response-indexed
  family of private draws, then uses the coordinate selected by the actual
  replies. This accounts for `SimTree`'s lack of post-request private sampling.
  Malformed or empty fibers have an explicit fallback that is absent under
  the generated-byte guard. No efficient sampling implementation is claimed.
- `Security.GuardedSigning` assembles the universal-key request and domination
  fields with the proved correction factor. Its simulator takes public inputs
  and actual component replies, without cells, offsets or undisclosed scalars.
- `Security.GeneralPayload` permits independent arbitrary forged tag indices
  and values. It embeds accepted raw base payloads without forcing source tag
  choices. Generic construction enlargement preserves complete simulator
  events and query budgets. It does not automatically transfer `ForgerBound`.
  Further raw ECV data can be added through the same enlargement mechanism.
- `Security.SourceSimulation` instantiates the actual four first-limit values
  55 through 58, proves the supported family nonempty, and lifts simulation
  to the general payload space. `simulatable` uses no supplied density or
  nonemptiness premise. `factor_lt` proves the literal ENNReal loss is below
  `1+2^-117`. `simulator_within` retains the zero direct-hash-query budget;
  the eleven component requests are still present.
- `Security.CanonicalBlocks` gives an exact independent-table factorization
  over universal ALL field labels and every remaining byte address. Arbitrary
  adaptive client outputs, private randomness and query budgets are preserved.
  `Sighash.AlternativeContexts` recovers all alternative messages from actual
  equal fields under one hash function, or produces the compared component
  collision or selected-outpoint duplicate. A fixed selected index removes
  the duplicate branch. Representatives remain hash-dependent; byte-domain
  separation does not make their addresses independent of ALL responses.
- `Security.CanonicalHit` takes the same accepted raw spend and actual completed
  SHA receipts to the universal field-block counting event. The actual selected
  input index fixes the representative class, so representative preservation
  is replaced by an explicit compared-component collision branch. Prepared
  transaction/UTXO/P2WSH data, witness, full trace and original collision cases
  remain unchanged. Alternative addresses still depend on the component hash;
  an independent-table probability bound is not inferred from byte separation.

At the P13 milestone, the puzzle checker remains a parameter. A complete
concrete `ForgerBound` must permit arbitrary accepted ECV witnesses and actual
non-ALL digest answers; substituting the honest `SourcePass` predicate would
exclude valid adversarial branches. General payloads preserve raw base values,
not yet all short signatures, A/B keys and transaction/context fields. The
checker/accepted-trace bridge and its counting proof must supply those details.

All thirteen new modules are covered by the [P13 record](../verification/p13.json),
including individual kernel replays, full imported axiom audit and source hashes.
The upstream submodule and historical verification records remain unchanged.
Concrete hashes are not proved random oracles. Production prequeries, adaptive
component-hash/alternative dependencies, production setup/retry behavior,
native source/runtime correspondence and quantum-query security remain open.
This is a literal signing-simulation result, not complete protocol unforgeability.

## Concrete forger bound and shared-hash query events

P14 instantiates the pinned framework's `ForgerBound` without assuming the
soundness goal. `Security.CurvePuzzle` parses the actual disclosed roots and
uses concrete-curve `RelaxedAccepts` for every gate, allowing arbitrary short
signature scalars, A/B keys, hash types and forged tag choices. Its trace bridge
comes from the actual authenticated ECV transcript. `CurveForgerBound` proves
that literal malleability implies the same released-index counting predicate;
the source's first-plan cap supplies multiplicity one. `ChallengeExtension`
adds independent non-ALL challenge coordinates while preserving the entire
simulator request/output law and its zero direct-hash-query budget.

`Security.ConcreteSimulation` connects the actual first DER limits 55 through
58 to the four pinned upstream arithmetic certificates. The strict bounds are
`α < 2^-87+2^-123`, `2^-79+2^-123`, `2^-71+2^-123`, and `2^-63+2^-123`.
These exponents are the certified strict integer bounds, not a claim that the
upstream descriptive parameter names 88/80/72/64 are exact security exponents.
The nine-word reduction bias is charged once to the complete event.

`Security.HeterogeneousConstruction.advantage_le` averages the literal
fixed-oracle construction reduction over the actual ideal generated-key
experiment. It discharges both base terms with the heterogeneous HashChain
bound, using separate challenge and base-hash query budgets. Writing these as
`Qc` and `Qh`, with `r` signing rounds and nonce space `R`, the result is

`Γ*B(Qh) + B(Qh) + (Qc*r + r*(r-1)/2)/|R| + (Qc+1)*numericAlpha`.

The simulator uses only actual disclosed roots and public data, and
`Γ < 1+2^-117`. The challenge table and signing nonces in this theorem are
independent uniform draws. The base hash domain is the literal upstream Item
domain; this theorem does not silently use a homogeneous table distribution
or extend that domain to arbitrary raw Script queries. A separate event-transfer
lemma charges bad generated setup when only a good-guard connection is known.
The guarded intermediate game itself needs no extra conditioning denominator.

The shared-byte proof advances through explicit deterministic and probability
interfaces:

- `Sighash.ComponentDependencies` identifies the three ALL component inputs
  and the optional SINGLE input. Own-block dependence implies a concrete
  self-embedding witness in an ALL serialization input of at least 157 bytes.
  `StableAlternatives` chooses representatives after erasing their own block,
  proving stability under own-block resampling. Actual messages agree or expose
  a component collision, selected duplicate, or self-embedding event. Common
  selected-index representatives remove the duplicate branch locally; an
  adaptively chosen index still needs a game-level treatment.
  Choice-based representatives may name unqueried component inputs; their
  collision witnesses are not automatically covered by a queried-collision
  bound. History-based representative extraction or a separate prediction
  argument remains required.
- `Security.ComponentCompletion` retains the original result while appending
  three ALL component requests to the 25 witness digest requests. This costs
  at most 56 additional raw SHA queries. `FlatQueryLog` proves that populated
  flat cache entries arose from actual external calls in the same execution,
  including private uniform sampling. `ComponentExposure` connects the actual
  self-embedding witness to that log and exact flat-table answer. These three
  ALL requests suffice for this bad-event witness; full alternative-mode
  consistency may also require the SINGLE request.
- `Security.SelfEmbedding` counts contiguous 32-byte windows by injectivity.
  `PrivateQueryBound` compiles private draws to an independent distribution
  of deterministic trees, preserving the full return value and ordered flat
  log. It proves the actual adaptive query bound `Q*(B+1-32)/2^256` for inputs
  of maximum length `B`, with natural-number subtraction. Repeated queries
  are covered and private randomness is not replaced by a memoized oracle.
  The finite family construction makes no efficient sampler claim.
- `Security.InnerDigestRouting` proves that an exactly 32-byte component
  input really performs two inner queries, and gives exact owner-footprint
  locality for a fixed initial cache. Such inputs occur, for example, for
  eight serialized sequences or an output with a 23-byte script. This is not
  an outer flat Hash256 cell. Its support-level potential-alias condition is
  not asserted to be a small per-execution event; causal cache/owner coupling
  and its probability charge remain required.

`Security.DeterministicSchedule` retains the actual bad-event mass in Step1
for any fixed schedule and specializes to sequence/locktime enumeration.
Queries to a known failed candidate after signing can trigger that event;
the uniform-nonce collision term cannot be reused. `RejectedSampling` proves
exact full-value rejection couplings, both marginal laws, mismatch probability,
and fixed-mask product laws with the unused suffix unchanged. It does not yet
connect an adversary's prequery cache and observed first-success output to
that residual product or prove an adaptive `q*p_success` charge.

`Generator.MutableNonceSearch` proves the source-shaped transaction-field
writes as well as the exact existing search result. Successful return leaves
the accepted nonce in the transaction. A reached positive limit writes the
last attempted locktime; natural exhaustion may retain the last prefilter-hit
locktime or the original value when no hit occurred. Python extraction/runtime,
incremental hashlib state and final witness/RFC6979 construction remain separate.

The [P14 record](../verification/p14.json) records individual module replays,
the full imported axiom audit, source hashes and publication checks. These
extensions leave the pinned upstream source and historical records unchanged.
Complete shared-oracle production soundness is still open. Concrete SHA is not
proved a random oracle; quantum queries, ledger authenticity and native
Core/compiler refinement retain their separately stated boundaries.

## Causal query histories and observed signing laws

P15 closes two interfaces left by P14 without assuming the desired soundness
statement. The selecting context comes from recorded component receipts, and
the post-signing table law comes from the actual adaptive transcript and full
first-success observation. Neither is an assumed preservation or uniformity
interface.

- `Sighash.ObservedContexts` selects a representative only among serializable,
  admissible contexts whose three ALL component digests occur in a finite
  history. `Security.ObservedCompletion` derives that history from the same
  raw SHA receipts. A digest collision decomposes into a raw collision with
  two distinct, actually queried inputs. An arbitrary representative from
  the full table can involve unqueried inputs; P13/P14 preservation statements
  alone therefore cannot be charged by the query-count birthday bound.
- `OwnerChronology`, `CausalAliases` and `CausalByteHistory` retain exact receipt
  order, including repeats and earlier second-hash queries. If a response is
  embedded in another query's bytes, it must occur earlier unless a fresh
  answer was predicted by an earlier or current input. This proves that all
  three ALL-component digests are known in the strict prefix before the first
  chosen canonical coordinate. The SINGLE component digest is not claimed to
  be known at that time; its later hash read remains explicit.
- `ObservedCanonical`, `CausalCanonical` and `CausalTrace` use that actual prefix
  for context reconstruction and transfer the same accepted witness, parsed
  ECV facts, payload indices and prior requests to the complete counted event.
  The 25 digest agreements come from the same supported good flat execution.
  A fixed selected-index specialization removes the duplicate-outpoint branch;
  it does not account for choosing that index adaptively for free.
- `PastInputPrediction` proves `Q²*(B+1-32)/2^256` for at most `Q` raw queries
  of maximum length `B`. The first-target query prefix is invariant under
  resampling its answer, so at most `Q` prior/current inputs each contribute
  their finite contiguous-window count. `RawCollisionBound` proves the actual
  cached-oracle birthday bound `Q*(Q-1)/(2*2^256)`. Both include private random
  coins, repeated accesses and exactly 32-byte inputs. `CausalBadBound` combines
  these two events without an independence assumption; the 28-digest completion
  costs at most 56 further raw queries. `ComponentProbability` separately
  instantiates the same-run flat self-embedding bound.
- `FirstSuccessResidual` and `AdaptiveResidual` prove the exact full residual
  table law after an adaptive prequery transcript and the literal signing
  result, including its accepted challenge and payload. Cached cells are fixed,
  failed prefix cells are restricted to rejection values, and unqueried suffix
  cells remain uniform. The schedule may depend on the observed prequery result.
  `MaskedResidual` realizes this law as a concrete product sampler;
  `RejectedQueries` and `ObservedQueries` prove both all-event continuation
  inequalities with loss `q*p_success`, retaining the complete continuation
  result and ordered query answers. `ScheduleContinuation` removes the
  rejection-sampler premise: a witnessed rejected prefix supplies its sampler,
  and an empty mask gives an exact fresh-cache law. No uniformly random nonce
  is assumed. Exhaustion has its separate exact residual law; the continuation
  theorem here concerns an observed successful return.
- `Hash.StreamingSHA256` implements a compression accumulator, unfinished
  buffer and total byte count. Block-append algebra, the state invariant,
  update associativity, exact final padding and copied-prefix branches prove
  equivalence to the existing one-shot SHA256 model. `Generator.IncrementalSigningHash`
  connects the actual BIP143 prefix slice and appended little-endian locktime
  and hash type to this streaming algorithm, rebuilding the saved state for
  each sequence. The digest is computed by compression, not defined to be the
  one-shot digest. This closes the Lean streaming interface, not the native
  `hashlib`, Python runtime or compiler correspondence.

These are exact classical finite-oracle theorems. At the P15 boundary, the production reduction
still needed the earliest canonical block prefix, outside-table locality of the
later non-ALL reads, and adaptive disclosure/counting composition. P16 below
closes the first two deterministic interfaces. Byte-domain
separation alone is insufficient for independence. Source runtime/compiler
correspondence, efficient implementation of the semantic simulator, concrete
hash security, full ledger validity and quantum-query security retain their
separate boundaries. The [P15 record](../verification/p15.json) records precise
source hashes, leaf kernel replays, the full imported axiom audit and publication
checks. Upstream remains an unmodified commit-pinned submodule.

## Actual prefix selection and fixed-schedule simulation

P16 closes the earliest-block and physical inner-hash interfaces and provides
a public simulator for the fixed signing schedule. It preserves the pinned
upstream definitions through imports; these are separately authored refinement
and composition proofs, not vendored upstream code or changes to the submodule.

- `DeferredPrivateTables` proves the exact joint law for the full original
  result, raw transcript and cache using independent alpha, beta and flat
  tables. Original private coins remain interleaved. The law includes failed
  runs and does not identify the simulator's internal random-draw log with the
  source's raw log. `GeneratedPool` proves actual 60-byte generated-root reads
  depend only on alpha, including their full cache; RIPEMD160 then gives the
  actual public commitments. `ConditionedFlat` translates a fixed alpha/beta
  raw client to universal canonical blocks with at most one block read per raw
  query. Its partition law requires a justified fixed pool.
- `FirstCanonicalBlock`, `ExternalPrefix` and `CanonicalBoundary` identify the
  earliest of the nine actual outer receipts and its exact same-execution
  external cut. `PrefixCache` reconstructs the boundary cache from ordered raw
  receipts. `PrivateBlockPrefix` stops before that query, retaining private coin
  observations, raw prefix, cache and pending continuation. Replacing only the
  protected flat block leaves the entire stopped computation unchanged, and
  resuming it gives the original full execution. No good-cache premise is
  needed for this locality law.
- `EarlyInnerOwners`, `InnerSelector` and `ComponentSelector` prove the physical
  SHA256d formula for a 32-byte SINGLE serialization. The prefix's allOutputs
  receipt makes its selected bytes known; no prediction makes any eventual
  owner already visible in the prefix, and no raw collision excludes a second
  owner for its first reply. `ComponentAvoidance` turns a current-block component
  address into an actual raw prediction cycle. `AllModeSelector` explicitly
  erases current-block flat cells and agrees with every actual BIP143 component
  and every hash-byte preimage on the same good completed run. This proves
  message equality; unqueried top-level digest values are not assumed known.
- `UniqueInputs` checks distinct serialized 36-byte outpoints in the actual
  decoded transaction. `CausalUniqueTrace` uses that check, the earliest block
  prefix and the original accepted witness/prior release to reach the counted
  event with admissibility equal to True. The fixed-index premise is removed;
  raw Prediction/RawCollision and existing disclosure/collision branches remain
  explicit. This extra transaction-wide check is not derived from local Script
  success or claimed equivalent to full Core validity.
- `PrefixPuzzle`, `AdaptivePuzzle` and `AdaptiveCurve` derive the ALL-only curve
  bound for checkers selected from the strict query prefix and outside table.
  They retain the literal base-forgery event. Non-ALL challenge values are
  arbitrary outside-selected functions, not independently sampled words.
  `FiberRate`, `SigningRate` and `SourceRate` derive public lower/upper success
  rates and the one-draw unnormalized domination from the actual source gate.
  `GeometricSchedule`, `SigningCoin`, `SigningGeometric`, `GeometricRequests` and
  `FixedScheduleSimulation` use that lower rate for a public geometric stopping
  sampler. The literal fixed-order signing rounds retain nonce, payload, full
  word block and all eleven actual requests. Their Step 2 bound pays one fiber
  factor and a separate literal bot-tree/exhaustion term, without a factor
  linear in the schedule length. Prequery/exposure accounting remains separate.
- `SourceSerialization` proves independent minimal big-endian/sign-prefix DER
  serialization and compressed-coordinate encoding. `WitnessAssembly` follows
  the pinned source's reversed eight groups, sorted three tags, ordinary
  signature and final script. It proves the 44-item stack/45-item wire witness,
  exact positions, actual selection trace, first-plan/cap/count behavior and
  source short-signature constraints. Native scalar multiplication, ordinary
  RFC6979 signing, Python extraction and full honest-verifier completeness are
  not claimed by this assembly theorem.

These results still need one actual shared-raw-SHA security-game composition:
combine the stopped prefix and alternatives with adaptive disclosure counting,
charge prequeried deterministic-schedule successes and rejected-cell exposure,
and transport the base-forgery branch through that same physical oracle. Fixing
an independent full base SHA table after conditioning alpha/beta would not prove
that step. Native Core/Python/hashlib correspondence, RNG/retry behavior,
simulator efficiency, ledger authenticity and quantum queries retain separate
boundaries. Concrete hashes are not proved to be random oracles.

The [P16 record](../verification/p16.json) contains 28 new individually replayed
modules, the complete imported axiom audit, source hashes and publication checks.
No prior proof module was modified apart from the import-only aggregate root.

## Actual accepted prefixes and shared-byte base reductions

P17 connects the completed accepted trace to the actual prefix counting event
and supplies public base reductions whose transaction challenges use the same
physical SHA oracle as the base game. These are independent extension modules;
the upstream submodule and every earlier proof module remain unchanged.

- `AlternativeSelector` and `SelectorRun` derive their selectors and boundary
  cache from the same completed execution. All hash-byte preimages agree, and
  digest agreement is limited to actual receipts. `PrefixCounting` uses only
  the strict prefix before the first canonical coordinate. `ProbedBlocks`
  records an actual block probe even when the outer query does not read its
  digest. `PrivatePrefixCounting` preserves the full original result, ordered
  raw transcript and cache while charging at most Q times the explicit curve
  count. Private random draws are not charged as raw SHA queries.
- `AcceptedPrefix` transfers the same authenticated payload and request
  transcript to that counted event. It derives the earliest cut, all 25 witness
  receipts and component coverage from a completed execution. Raw prediction,
  collision, nonderivability, commitment collision and duplicate-input branches
  remain explicit. The raw-spend theorem retains the original Prepared object,
  P2WSH binding and authentication exceptions. Its `Completion` input requires exact same-run coupling data and actual
  completion-query inclusion. P18 below constructs these data from actual good
  executions with checked address metadata; the charged metadata generator
  remains a separate obligation.
- `GeneratedSetup` proves the joint mixed-client law before deriving the
  alpha-dependent public pool. The actual 113-root loader and continuation use
  the same cache, and its pool-dependent canonical partition retains failed
  runs. The internal honest-signer interface contains all tags; this is not an
  adversary interface. `HonestOracleLocality` proves that source search and all
  legal request-only replies depend only on actual root SHA answers and their
  RIPEMD commitments. It does not fix the complete shared SHA table.
- `SharedBaseQueries`, `SharedChallengeReduction` and `FullSourceSimulation`
  retain literal base requests, full returned values and the actual shared
  hash table. Public challenge programs are compiled into the base adversary,
  including both SHA256d calls at their actual returned-byte addresses.
  `FullChallengeProgram` computes all three ALL component hashes and nine
  canonical digests with at most 24 raw SHA queries. `SourceByteBounds` applies
  the generated-key bound in the original uniform full-byte SHA/RIPEMD game:
  the two public reductions together cost at most
  `(Gamma + 1) * securityBound(Qh + 24 * Qc)`. Adversary nonce labels range over
  all sequence/locktime pairs. This bounds the reductions, not yet the complete
  real signing and accepted-spend experiment.
- `SigningExposure` charges successful cached candidates rather than all
  rejected prequeries. `CacheRefresh` proves an exact involution preserving the
  entire adaptive prequery observation while refreshing the signing table.
  Both directions retain the literal first successful release, including the
  no-release outcome, with error at most `2 * Qpre * upperRate`. There is no
  factor linear in the signing schedule length. A complete continuation after
  signing, including the all-failed conditional branch, remains to be composed.

The [P17 record](../verification/p17.json) lists the 15 individually replayed
modules, aggregate build/audit, exact source hashes and public-tree checks.
The remaining security task is one joint experiment connecting real cached
signing, actual completed raw acceptance, independently justified disclosure
parameters and these public base reductions. Supplying a later disclosure as
an arbitrary prefix parameter, or assuming the desired event transfer, would
not discharge it. Native implementation refinement, RNG/retry behavior,
simulator efficiency, ledger authenticity and quantum-query security remain
separate. Concrete SHA is not proved to be a random oracle.

## Complete signing observations and concrete completion data

P18 removes the assumed completed-execution equality from the deterministic
counting bridge and combines the success/exhaustion continuation laws into one
signing experiment. It also makes the released disclosure and programmed-block
counting interfaces concrete. Upstream remains the same unmodified submodule.

- `CompletionExecution` reconstructs a raw answer table from the final good
  cache and proves structural replay of the entire adaptive result and ordered
  log. The returned metadata contains exactly 25 witness addresses and at most
  four component addresses. Their interpretation as actual checked byte inputs
  derives inclusion and a `Q + 58` raw-query budget. `PrivateCompletion` moves
  only the original client's coins into independently sampled deterministic
  trees and appends exactly one completion. Supported actual runs supply the
  tree, its budget and concrete `AcceptedPrefix.Completion` data. The metadata
  must still be generated by a charged verifier/trace computation; arbitrary
  free evaluation of a complete hash table is not justified by this theorem.
- `CacheRefreshGame` retains the entire original post-signing table as the
  completion of the original prequery cache. `CachedContinuation` answers
  cached cells without new probes while retaining every original challenge
  label/reply. `ExhaustedContinuation` handles the all-rejected branch, including
  the empty schedule. `ConditionalAveraging` sums only supported release fibers
  and pays the additive error once. `SigningPostRate`, `SigningPostGame` and
  `SigningGame` combine the actual prequery observation, exact indexed
  first-success or exhaustion release, and complete postquery observation with
  error `(2 * Qpre + Qpost) * upperRate`. There is no attempt-count multiplier.
  `SigningPatch` further derives the actual always-overwrite accepted-cell
  update with the same error, by replaying the accepted value through a pure
  one-cell cache. Original prequery observations remain unchanged. The
  schedule addresses are chosen from the prephase return; nonce injectivity
  alone does not establish that premise for component-dependent raw addresses.
- `SourceFreshRounds` bounds the literal fresh-round base-forgery event by
  `(Gamma + 1) * securityBound(Qh + 24 * Qc)` in the original full-byte
  SHA/RIPEMD generated-key game. Only the signing round words are independent
  fresh draws in that intermediate game. Actual shared transaction challenges,
  their component hashes, deterministic nonce order and exhaustion remain.
- `OfferedDisclosure` recovers an actual supported source assignment from each
  public offered request tree, its eleven honest replies, eight root and three
  tag indices, and exact arrangement count one. Those replies depend on actual
  root answers only. Public offer coins can be sampled before an independent
  prequery experiment. The fixed disclosed assignment gives the actual
  prefix-selected curve charge. `OfferedCounting` programs one fixed released
  block while preserving the original query observation and all non-ALL
  correlations, deriving `Q * alpha` for queried hits at other blocks.
- `ReleasedBlockSeparation` derives that other-block condition from different
  actual signed transaction/input/amount contexts, or exposes a collision in
  the same raw log. Both component histories and the forged transaction's
  extra distinct-input check are retained. Its Prepared wrapper uses the same
  decoded transactions and UTXO-associated contexts. Changing only a witness
  is not declared a different signed message, and block separation is not
  a claim of freshness relative to all earlier queries.

The [P18 record](../verification/p18.json) records 14 individually replayed
modules and the aggregate audit. The full actual raw-byte experiment still
needs charged verifier/metadata generation, physical nonce-dependent component
routing, the corresponding signing replacement, and the final event/budget
composition. Native Core/Python/hashlib refinement, RNG and retry semantics,
ordinary signing, simulator efficiency and ledger provenance remain external
boundaries. The work does not identify concrete SHA with a random oracle or
establish quantum-query security.

## Charged verification and physical signing addresses

P19 constructs the verifier and metadata programs whose existence was an
explicit P18 premise. It also derives the physical nonce-label routing for the
single-input CLI family. The upstream source remains an unmodified submodule.

- `EffectfulScript` translates every hash/signature instruction to an oracle
  computation, retaining the complete stack, separator suffix and rejection
  result. `OraclePrimitives` implements the actual shared SHA/RIPEMD calls,
  BIP143 branches, DER checks and concrete curve operations. `OracleScript`
  fixes the independent RIPEMD table while routing every SHA call, including
  32-byte inputs, to the same raw simulator. Oversized primitive inputs fail.
- `BoundedScript` proves interpreter equality using agreement only on reachable
  bounded items and permitted separator contexts. `DecodedScriptBounds`
  derives these invariants from the actual byte decoder, including unsupported
  and truncated-script rejection. `OracleScriptRefinement` connects complete
  fixed-script execution to the original reference Algorithms. The fixed
  program has an all-path query bound of 286: eleven commitment hashes,
  32 gate signature checks and the final ordinary signature, using conservative
  per-call bounds of two and eight.
- `PreparedComponentBounds` derives all transaction component byte bounds from
  the same serialized raw transaction, including the selected SINGLE output.
  `RawOracleVerifier.generated_eval` therefore has no independent component or
  context premise: for a domain bound at least 4,000,000, supported first-gate
  limit and public-key bytes of length at most 75, it equals the existing raw
  reference verifier. It checks the actual witness script even if that differs
  from the expected construction, retaining the explicit collision branch.
  Its conservative all-path bound is 80,002 queries, covering two P2WSH hashes
  and arbitrary resource-bounded scripts. This is a theorem about the existing
  subset reference interpreter, not universal Bitcoin Core acceptance.
- `WitnessTypeExtraction` proves that raw witness positions `5*i+4` hold the
  eight short signatures used by the accepted trace. `MetadataProgram` uses
  only those raw bytes and at most eight actual component SHA calls to emit
  exactly 25 witness addresses and at most four component addresses.
  `CheckedMetadata` recovers the same accepted trace and metadata interpretation
  from the successful charged program, with no trace or interpretation supplied
  as an input. Its optional completion retains the original return and records
  both SHA calls for each requested digest, adding at most 58 calls.
- `SourceComponentLocality` performs four actual SHA prereads for the
  nonce-invariant previous-output and output components. This retains a possible
  32-byte output input rather than pretending it belongs to the outer table.
  For the explicit single-input/one-output CLI family with output script length
  at most 42, the per-nonce sequence is a four-byte outer input. The actual
  canonical label is determined by the outside table, returned preread values
  and nonce, and is injective in the nonce. `SourceSigningPrephase` appends this
  real preread to an adaptive prephase, retaining its return, log and cache,
  and obtains the fixed-label signing comparison with error
  `(2*(Qpre+4)+Qpost)*upperRate`.
- `SourceScan` gives the literal original shared-hash scan result and the
  preread-based variant, including the successful nonce/payload/word and
  exhaustion. Their conservative budgets are 24 calls per original attempt
  and `4+20*T` for the preread variant. Same-run component and digest receipts
  connect an attempted physical candidate to its canonical answer block. The
  optimized and original raw logs are not asserted equal.

The [P19 record](../verification/p19.json) records 15 individually replayed
modules and the aggregate audit. Charged verification and fixed-script metadata
interpretation are now proved. Remaining composition must connect the same raw
Prepared/P2WSH result to completed counting, transfer the whole actual signing
and post-signing experiment, and sum the real query/bad-event charges. In
particular, rejected signing attempts mutate the simulator's hidden owner/raw
cache. Equality of the returned signing nonce does not identify that cache with
one computable from just the public release; a post-signing coupling must prove
this explicitly. The generic multi-input `Lock.search` is outside the proved
CLI routing family. Native implementation/extraction, ordinary signing and
honest-verifier completeness, RNG/retry behavior, simulator efficiency, ledger
provenance and quantum-query security remain separate boundaries.

## Whole-execution completion and post-signing routing

P20 connects the charged verifier to actual generated-key execution and makes
the signing cache's effect on later raw queries explicit. The upstream pin
and every earlier proof source remain unchanged.

- `RawCheckedMetadata` retains the original acceptance Boolean, actual
  Prepared transaction and UTXO-associated witness. It executes Script once,
  appends at most eight metadata calls and one 58-call completion, for an
  80,068-call suffix bound. If the accepted actual script differs from the
  expected script, both SHA inputs occur in that same completed query log;
  the exception is an actual recorded collision, not an unqueried pair.
- `RawAcceptedPrefix` appends that suffix to an arbitrary original byte client,
  retaining its complete return and dynamically selected raw transaction/index.
  The final good cache reconstructs the source and exact execution. Actual
  reports supply trace validity, address interpretation, request inclusion and
  a concrete `AcceptedPrefix.Completion`, with authentication exceptions still
  explicit. `GeneratedRecovered` proves that the actual 113-root loading
  prefix survives in this recovered source. `GeneratedAcceptedPrefix` uses
  it to remove the separately supplied pool-equality premise. No empty-cache
  verifier-only reconstruction is used to claim generated-key consistency.
- `RawTableReduction` retains the complete original raw result/log while
  transferring the finite uniform SHA experiment to independent alpha, beta
  and flat tables. Its useful branch includes a good final cache; the coupling
  pays one birthday term. Causal prediction/collision exceptions are removed
  in the original game and charged there. `PrivateRawReduction` moves original
  coins into independently sampled deterministic trees and averages only
  supported trees, paying each error once. `PrivateRawSpend` preserves the
  original reference acceptance law with an actual `Q+80068` query bound and
  a fixed external UTXO snapshot. Private draws are not charged as hash calls.
- `SourceScanTrace` derives coverage from only the actually visited signing
  prefix, including the optimized preread scan. `SourceScanOrder` proves its
  exact chronological raw labels and the consumed prefix determined by the
  successful position or exhaustion. Untouched suffix attempts are not given
  artificial receipts, and set inclusion is not substituted for log equality.
- `PostRouting` proves that raw replies need only the first-address/owner
  routing state plus the fixed tables. Cached reply values may be erased and
  reread with at most one flat query per raw postquery; the failure flag is
  not an answer input. `SourcePostRouting` translates this to canonical block
  queries and reconstructs routing from the consumed label prefix, preserving
  the postclient's full result and raw log at the original postquery budget.
  Rejected signing attempts are not rerun or added to that budget.
- `SigningPatchTable` proves a lossless joint law for the original prequery
  observation and completed post table. The ideal signing game can therefore
  use one uniform pre/post table patched at the accepted block, retaining the
  independent signing table and the existing exposure error.

The [P20 record](../verification/p20.json) records 12 individually replayed
modules and the aggregate audit. These results still need one final same-game
assembly. In particular, the released block is chosen using the actual
prequery result, so conditioning on that result does not leave a uniform
unconditioned table. The fixed-label `OfferedCounting` theorem cannot simply
be applied after that conditioning. Both already-queried and newly queried
forgery targets must be handled, with the actual unpatched-pre/patched-post
history and independently justified signing/disclosure draws. Private-tree
alignment with the generated prefix and all guard/base/causal charges must
remain explicit in the final theorem. Native runtime/compiler refinement,
ordinary honest signing, RNG/retry semantics, simulator efficiency, external
ledger provenance and quantum-query claims remain separate boundaries.

## Adaptive signing draws and old-target counting

P21 resolves two invalid shortcuts in the remaining composition: conditioning
on an adaptive prequery result does not preserve a uniform original table, and
conditioning on an independent signing table does not fix its value at an
adaptively chosen address. The new proofs preserve the original distributions.

- `IndexedSigningDraws` restricts the separately sampled signing table along
  each actual injective schedule, then replaces that restriction with an
  independent position-indexed vector. The full first success or exhaustion,
  position, payload and word are preserved. The vector can be sampled before
  the original table; the physical released address remains adaptive.
- `IndexedOfferedSimulation` composes this law with the concrete public
  request-tree simulator. Complete successful pre/release/post observations
  pay one source simulation factor and the existing additive
  `(2*Qpre+Qpost)*upperRate` exposure charge. Its event explicitly requires a
  successful release; it does not claim an exhaustion-security theorem.
- `AdaptiveProgramming` compiles an unpatched prephase and a patched
  postphase without replacing their chronological observations. For a target
  absent from the prequery log, resampling preserves the whole pre-observation
  and supplies a fresh-target bound at the conservative total tester budget.
  This block-level result still needs the physical scan/history connection.
- `HybridRawPrefix` derives old-target prefix invariance from the actual raw
  preexecution. `SinglePatchAlternatives` proves that the complete alternative
  message table after an arbitrarily chosen single-block patch is either the
  original alternative table or the universal fixed-word variant. The shared
  optional SINGLE component is essential. `AdaptiveOfferedCounting` combines
  these facts with actual prequery receipts, giving an old-target charge of
  `2*Qpre*alpha` for fixed independently offered words and disclosure data.
- `RoutingPrefix` proves equality of complete raw receipts before a target,
  including response-dependent selectors. A fixed-label virtual scan has the
  exact label-derived routing state. Its discarded responses are not claimed
  equal to independently sampled rejected signing words. `RoutingProbes`
  exposes each actual later canonical outer receipt, even when already owned
  by the scan, with at most one block query per raw call and unchanged full
  return/log/state. Virtual scan calls have not been charged as postqueries.
- `BytePrivateCompletion` moves the original private-client trees through the
  actual deterministic raw handler and one verifier/metadata completion,
  preserving the full result, raw log and final cache. `GeneratedPrivateTrees`
  derives both the literal 113-root prefix and its returned root replies for
  every supported original tree, including dynamically selected output data.

The [P21 record](../verification/p21.json) contains ten individual module
replays and the aggregate audit. Final composition must choose the verifier's
pool from actual queried root replies inside the original experiment; fixing
that pool after conditioning on alpha is insufficient. It must also connect
virtual scan-prefix provenance and actual post probes, assemble the physical
pre/sign/post execution, and retain every base-forgery, authentication,
causal, collision and setup-guard branch. No final sum of the old and fresh
physical counting terms is claimed here. Native implementation/compiler
refinement, honest ordinary signing, RNG/retry semantics, simulator efficiency,
external ledger facts and quantum-query security remain separate boundaries.

## Generated execution and public witness decoding

P22 moves the remaining composition closer to the physical execution without
assuming the accepted-spend conclusion or treating hidden signing responses as
public observations.

- `DynamicRawSpend` and `GeneratedRawReduction` choose the verifier pool from
  the actual queried 113-root prefix inside the original experiment. Original
  private trees, returned roots, acceptance, raw logs and final cache are
  preserved. The verifier/metadata/completion suffix costs 80,068 raw calls;
  the complete bound uses `113+Q+80068`. The original-game comparison pays the
  explicit birthday term plus the causal-bad charge. Generated reference
  agreement and the accepted-byte outcome are derived on the same run.
- `SourceExecution` and `GeneratedSourceExecution` connect the literal physical
  prephase, component prereads, indexed scan and postphase to the signing game.
  Pool injectivity is an explicit setup guard; the search-equality premise is
  discharged for generated keys. For the single-input/single-output CLI with
  output script length at most 42, the four actual component prereads are
  charged. `WholeSigningSimulation` retains the no-signature base experiment
  when the search exhausts. The full comparison uses one successful-source
  factor, that explicit idle term, and
  `(2*(Qpre+4)+Qpost)*upperRate`; exhaustion is not assumed to have zero loss.
- `VirtualScanPrefix` and `VirtualScanCounting` establish the joint old/fresh
  event bound `(3*Qpre+Qpost)*alpha`. The tester executes the actual pre/post
  programs, preserving full raw observations and the routing state; it does
  not charge virtual scan calls as postqueries. This is a bound on the
  explicitly defined virtual-history event, not yet a bound on every accepted
  physical spend.
- `MinimalScan` removes the nine hidden canonical second-layer replies from
  each 20-label candidate. Its 11 retained labels give exactly the same routing
  state and subsequent post observation, including exhaustion. This does not
  assert equality of hidden rejected words. Receipt provenance and causal
  safety after deletion still require proof: deleting an earlier query can
  change whether a later response counts as a past-input prediction.
- `RoutingSafety` reconstructs the full failure flag and cache-presence shadow
  from labels and the first-layer table. `RestoredPostCache` builds a consistent
  full cache with that same shadow for the patched post table, then proves
  exact post replay and preservation of cached setup answers. It does not
  assume that original preexecution and patched postexecution share one global
  oracle. `RoutingFirstAccess` stops before a protected outer query or an inner
  query already owned by a protected address. Its cut retains the pending
  continuation, chronological prefix and boundary shadow, without a
  no-initial-owners premise.
- `WitnessPayloadDecoder` computes the literal base-game payload from public
  pool data and actual witness slots. Under the explicit unique-pool guard,
  accepted trace checks prove verification. Matching one witness fixes all
  payload values and chain depths, hence derivability, even when indices are
  represented differently. The executable decoder spends eight SHA256 and
  eleven RIPEMD160 calls. Neither a hidden trace nor reference openings are
  inputs to that decoder. The public base-game adversary adapter remains a
  separate integration step.

The [P22 record](../verification/p22.json) records twelve individual kernel
replays and the aggregate axiom audit. The main remaining formal seam is the
accepted-spend transfer to the counted minimal/virtual history, using actual
causal timing and restored post semantics. The final theorem must combine it
with public base-forgery reductions, generated setup guards, authentication,
raw collision/prediction events and all query budgets in one experiment.
Native implementation/compiler refinement, ordinary honest signing and
RNG/retry semantics remain open; concrete SHA is not proved to be a random
oracle. External ledger validity and quantum-query security remain outside the
classical finite-query model.

## Fresh releases and retained physical history

P23 supplies explicit conditions and probability charges needed to reconcile
the original prephase with the programmed postphase.

- `GeneratedSetupCharge` bounds failure of injectivity of the actual generated
  pool by `choose(113,2)*(2^-256+2^-160)` in the independent alpha/RIPEMD
  experiment. Every fixed generated secret vector suffices: its 60-byte roots
  are injective by the proved scalar/DER construction. The setup sampler may
  be arbitrary before the independent tables are drawn. Arbitrary subsequent
  private computation retains the same failure mass. The good setup is an
  event in the original distribution, never a renormalized sampler.
- `FreshReleasedLabel` bounds a successful independent signing release at an
  actually prequeried label by `Qpre*upperRate`. It filters that case before
  the successful-source simulation, leaving the explicit idle/exhaustion
  term. `GeneratedFreshExecution` instantiates the result for the actual
  generated CLI scan and four component prereads. Its exposure charge is
  `(3*(Qpre+4)+Qpost)*upperRate`, with one source factor. This is a conservative
  extra query charge, not a claim that the original coupling's tighter
  exposure constant already implies fresh releases.
- `FreshSourcePrefix` proves that programming a label absent from that actual
  enriched prelog preserves the complete preprogram return, typed log,
  physical cache and block transcript. The release label may depend on the
  whole original pre-return. Its freshness is supplied by the charged event
  above, rather than by an assumed oracle independence property.
- `MinimalScanReceipts` derives the exact eleven retained receipts of each
  actually visited candidate as an ordered sublist of the real source log.
  The released index determines the consumed prefix; exhaustion retains every
  candidate. `MinimalScanRestore` proves that these receipts remain cached
  after arbitrary canonical-table replacement with alpha/outside fixed, and
  agree with the same recovered post source. They are not counted as new post
  queries and contain no hidden rejected canonical word.
- `RestoredComponents` preserves actual component receipt pairs through
  programming their own canonical block. This includes an exact 32-byte
  component whose two SHA calls both use the inner domain. An owning target
  at the first input gives a causal cycle; an owner at the first reply gives
  a raw collision. Both exceptions refer to the full original raw log, not
  an erased transcript. Actual component history therefore remains valid for
  the recovered post algorithm outside those explicit exceptions.
- `WitnessBaseReduction` compiles a public witness-producing query/request
  program followed by the nineteen-call decoder into the pinned literal
  base-game tree. Arbitrary prior requests, offered replies and aborted
  requests are preserved. Verification and nonderivability of a payload
  matching the actual witness imply a win by the executed public decoder.
  The original full-byte game gives `securityBound(Q+19)` for this public
  adversary; no bound is applied after conditioning on a hidden full oracle.

The [P23 record](../verification/p23.json) contains eight individual kernel
replays and the aggregate audit. The actual source offered continuation still
needs a fully public byte-query implementation and the corresponding base
transfer. Arbitrary forged openings can be 32 bytes and overlap a programmed
second-layer address, so honest 60-byte root lengths alone do not establish
that transfer. Removing hidden canonical replies can also change first-query
causal events; retained receipt consistency alone does not remove this gap.
These branches, the accepted-spend/counting implication and the final joint
original-game bound remain open. Native implementation refinement and the
other trust-register boundaries remain separate obligations.

## Public offered programs and causal erasure

P24 closes deterministic public-program and recovered-acceptance interfaces,
while exposing the distributional seams still needed for the final bound.

- `PublicWitnessPrograms` constructs a public nine-address SHA patch from
  eleven real queries: two for the sequence digest and nine canonical first
  hashes. It intercepts only the selected 32-byte SHA addresses. The public
  prephase includes the four actual component prereads.
- `PatchedWitnessDecoder` executes the nineteen-call witness decoder under
  that patch. An arbitrary forged opening may itself be 32 bytes. If it hits
  a patched address, the public adapter can instead output the corresponding
  programmed word as a depth-one tag in every slot of the permissive base
  scheme. This changes admissibility only; allowed requests, signing and
  derivability remain the literal base interfaces. Accepted nonderivable
  output gives an original-oracle base win or an explicit equality between
  a programmed word and an honest root's SHA tag.
- `ReleasedTagCollision` proves that this equality is an actual raw SHA
  collision in the same generated execution. The two recorded inputs are a
  60-byte generated root and a 32-byte candidate second-hash address. Receipt
  provenance follows from the literal 113-root loader and the actually
  visited first-success scan. On the good generated execution, the root
  values equal the setup alpha tags. No collision at an unqueried input or
  equality of entire recovered oracles is assumed.
- `PublicOfferedWitness` preserves the actual public pre/request/post run,
  offered request transcript, idle branch and witness decoding. The public
  base adversary has budget `Qpre+Qpost+34`, including four prereads, eleven
  patch-preparation calls and nineteen decoder calls. Its original full-byte
  advantage is bounded by `securityBound(Qpre+Qpost+34)`, also for a private
  sampler of clients chosen from the public key alone. Transferring the
  factorized offered experiment to this original public program is a further
  distributional obligation, not a consequence of that bound alone.
- `RestoredGeneratedSource` obtains honest-root retention and the same public
  pool/key/request transcript from the actual generated prefix and good
  restored post cache. `RestoredAcceptedSpend` then derives accepted trace,
  metadata and canonical/component SHA receipts from the charged raw checker
  and completion suffix (`Q+80068`). The post-only recovered source is used
  consistently; a global source spanning the unpatched prephase and patched
  postphase is not assumed.
- `CausalErasure`, `MinimalScanAnnotations`, `ErasedPostRead` and
  `ScanAddressSeparation` identify precisely how deleting hidden candidate
  receipts can create a new first-query prediction. The exception is a real
  post read of an earlier erased canonical coordinate, with its output in a
  retained earlier/current byte window. Ordered occurrence annotations and
  actual cache ownership discharge query provenance and address separation.
  These deterministic results do not assign fresh randomness to a released
  programmed coordinate or a whole nine-word block.
- `FreshCoordinateWindows` proves the finite-window bound for a single fresh
  coordinate. An input list has the explicit capacity
  `sum(input.length+1-32)`. For an adaptive coordinate-query client with at
  most `Q` calls, a window list invariant under resampling the tested
  coordinate and of capacity at most `C` gives charge
  `Q*(initialCapacity+C)/2^256`. A cached version excludes already fixed
  values. A concrete first-query-prefix corollary has
  `C=Q*(B+1-32)`. The actual post-routing compiler must establish that
  invariance; conditioning on an adaptive pre-return is not a substitute.

The [P24 record](../verification/p24.json) includes eleven individual kernel
replays and the aggregate axiom audit. Remaining formal work includes retaining
all nine already public successful-candidate replies, instantiating the fresh
coordinate bound for erased rejected replies, transferring accepted physical
spends to the joint curve event, proving the reverse public-program law, and
assembling all charges in the same original generated-key experiment. Native
Core/Python/runtime refinement, ledger authenticity and quantum-query security
remain separate, explicit trust-register boundaries. Full protocol soundness
is not claimed.

## Retained scan windows and public game interfaces

P25 proves the following interfaces without modifying the pinned upstream
submodule or assuming the target protocol soundness conclusion.

- `ReleasedScanAnnotations`, `ReleasedScanInputs` and `ReleasedScanRestore`
  retain all twenty receipts of the successful candidate, whose nine words
  are already public, and eleven receipts for each rejected candidate. Actual
  candidate inclusion derives cache presence and ownership. No rejected
  second-hash reply is silently treated as public.
- `RoutingCoordinatePrefix`, `CoordinateReadReceipt` and
  `ErasedCoordinateEvent` connect an actual erased-history prediction to its
  first owned second-hash coordinate read. The strict retained prefix and
  ownership come from the same execution. `CoordinateWindowGame` and
  `CoordinateBackground` prove resampling invariance of guarded windows,
  including adaptive prequeries and cached released values.
- `CanonicalBackground` and `CanonicalCoordinateLaw` prove the exact law of
  canonical coordinates with noncanonical values fixed.
  `SourceCoordinateWindows.source_bound` then gives
  `q * ((20*T + q) * (B + 1 - 32)) / 2^256`, where
  `q = Qpre + Qpost`, `T` bounds attempted candidates and `B` bounds byte
  input lengths. The attempt limit enters the finite window capacity; the
  tester still charges actual pre/post queries. No whole-block freshness or
  conditioning on an adaptive pre-return is assumed.
- `RetainedScanPrefix`, `RetainedScanExecution` and `RetainedScanCounting`
  establish structural replay, cache domination after dropping only selected
  second-hash receipts, and counting over the retained history. All outer
  queries remain present. Prefix resampling is proved for this history, and
  its old/fresh target split gives `(3*Qpre + Qpost)*curveAlpha`. This is a
  counting theorem; transferring actual accepted spends into its event is a
  remaining obligation.
- `LocalPatchCache`, `PublicPatchRouting` and `PublicPatchPreparation`
  identify the public nine-address inner patch with the restored selected
  flat block on the actual good execution. All eleven preparation calls are
  already in the candidate cache. The proofs preserve the entire post
  return, internal log and routing state, and derive readiness from real
  receipts.
- `DummyPrefix` and `DummyOfferedWitness` erase a discarded physical prefix
  in the original raw-table experiment. The independent good-event mass is
  bounded by its raw counterpart, and the public base adversary retains
  budget `Qpre+Qpost+34`. The proof-only discarded prefix does not need a
  separate query-bound assumption for this exact erasure identity.
- `GeneratedSourcePrephase` absorbs the actual 113 SHA-root queries into the
  internal source prephase and preserves the full cache and log. The public
  post program receives only its own prior query log; setup inputs and root
  replies are not passed as hidden adversary data.
- `RawWitnessAdapter` parses the actual selected transaction input and wire
  witness using the public UTXO context. Actual completed acceptance identifies
  that same witness. This pure adapter adds zero oracle queries and does not
  rerun the checker or take a proof report as runtime input.
- `HonestRequestProgram` interprets literal allowed disclosure requests using
  the real shared SHA oracle and private game-service roots. Its service
  replies and transcript agree with the base request tree; private roots are
  not parameters supplied to the public adversary constructor.

The [P25 record](../verification/p25.json) records twenty-two individual kernel
replays and the aggregate axiom audit. The remaining central work is actual
accepted-spend transfer to the retained selector/counting event, the reverse
public-program law in the original generated-key experiment, and a single
bound combining setup, causal/collision, fresh release, base, curve, window
and exhaustion terms. Full protocol soundness remains unproved. Native runtime
refinement, ledger assumptions, concrete hash assumptions and quantum-query
scope remain explicitly separate in the trust register.

## Actual acceptance and generated game comparisons

P26 strengthens the interfaces used to compose the original experiment.

- `GeneratedSecurityPrefix` reorders only independent samplers, preserving
  the actual setup, terminal table, original private query trees and complete
  raw result. It combines generated-pool collision failure with the original
  birthday and causal charges at `113+Q+80068`, before conditioning on any
  generated public pool. `GeneratedAcceptanceCharge` instantiates that event
  with the actual generated-script verifier on spending bytes, input index
  and UTXO context. Its residual accepted branch remains explicit.
- `SourcePrephaseProgram` upgrades setup absorption to equality of oracle
  programs, valid for arbitrary stateful handlers. Exact loader-log length
  is proved on every supported path. The internal setup prefix is retained
  once, while exactly that prefix is removed from the public post argument.
  `PhysicalSourceBudget` proves the separate physical signing budget
  `Qpre+4+20*T+Qpost`; this does not replace the smaller public base budget.
- `RetainedSelectorRun` derives a genuine good retained execution from the
  actual restored post cache. Its retained responses agree with the same
  post-only recovered source; no common oracle for discarded original
  responses is assumed. `RetainedAcceptance` uses actual completed witness
  and component receipts to derive strict-prefix ALL coverage and a curve
  hit at the forged transaction's exact prepared context. Nonderivability,
  commitment collisions, retained-history prediction/collision, duplicate
  input and released-target branches remain explicit. Final alignment with
  the counted retained prefix is a further composition step.
- `CanonicalRelease` identifies the actual released cache with canonical
  block programming. `FactoredScanAnnotations` reconstructs all ordered
  candidate receipts from one actual good run, including repeated inputs.
  `SourceErasureProbability` and `SourceErasureExecution` derive the concrete
  deleted-history exception from restored shadow replay, post-goodness and
  unchanged pre-observation. No independently supplied good Run or hidden
  reply witness is needed by the final event. Its charge remains
  `q*((20*T+q)*(B+1-32))/2^256`, with `q=Qpre+Qpost`.
- `HonestRequestGame` retains literal 113-root keygen, actual public-key-only
  adversary sampling and the complete honest request transcript in the
  reverse comparison. An independently sampled finite public-key-indexed
  family has the exact original marginal even when the tree type is not
  finite. `HonestRequestSuffix` supports a real oracle-program classifier
  after that execution. The useful branch must be good after the suffix;
  goodness of an earlier prefix does not by itself establish this. A
  concrete cached winning classifier remains to be connected.

The [P26 record](../verification/p26.json) contains twelve individual kernel
replays and an aggregate axiom audit. The full protocol theorem is still open:
the actual root-reply-driven physical signer must be connected to the fresh
source comparison, retained acceptance must align with its probability event,
and the observed base-winning classifier and all exceptional branches must
be assembled into one generated-key bound. Concrete-hash, native-runtime,
ledger and quantum-query boundaries remain as recorded below.

## Physical program, visible events and derived authentication

P27 closes several deterministic seams needed by the final probability
composition. The pinned upstream submodule remains unmodified; these are
extension modules importing its definitions and the earlier local proofs.

- `GeneratedPhysicalProgram` defines the actual root-reply-driven signing
  client. The private honest service uses the generated roots and tags;
  public pre/post clients receive only the documented public arguments.
  `GeneratedPhysicalAcceptance` connects this program to the original raw
  spending-byte verifier. Its initial bad-event budget is
  `113+Qpre+4+20*T+Qpost+80068`.
- `GeneratedPhysicalExecution`, `DeterministicPrivateTrees` and
  `GeneratedPhysicalTables` prove exact execution and tree-collapse laws,
  preserving the generated root list, return value, ordered raw log and
  final cache. `SourcePostCompletion` and `GeneratedPhysicalCompletion`
  move the actual verifier and one metadata completion into the source
  postphase at `Qpost+80068`. These equalities do not require a good cache.
  The final completed fresh-source comparison is a subsequent step.
- `RetainedCountingRun`, `RetainedCountedSpend` and `GeneratedRetainedSpend`
  connect actual accepted metadata to the bounded retained tester. The
  same 113-root prefix supplies the post-only recovered pool and cache
  invariant. The prephase condition is exact unchanged observation;
  it does not assume that every released first-layer input was unqueried.
- `SourceRetainedHistory` identifies the exact chronological kept log:
  eleven receipts per rejected attempt and twenty for the released one.
  Its `visibleScan` contains no unreleased canonical reply.
  `ObservableCoordinateEvent` uses only visible phase records and the
  current post reply, and proves equivalence to the coordinate-window
  event. `SourceVisiblePrediction` derives visible no-prediction or that
  observable exception from the actual full no-prediction branch. Thus
  source simulation need not carry hidden rejected replies. The window
  charge remains `q*((20*T+q)*(B+1-32))/2^256`.
- `DerivedWitnessAuthentication` proves that a derivable decoded accepted
  witness has the exact selected reference opening/tag bytes, using honest
  requests and the same injective public pool. It does not assume global
  SHA or RIPEMD injectivity. `DerivedRetainedSpend.accepted` therefore
  reaches decoded base nonderivability or retained counting without a
  separate opening/tag authentication-collision branch. Raw prediction,
  raw collision, duplicate inputs and equality to the released target
  remain explicit and must be handled in the final theorem.
- `BaseClassifier`, its read-provenance modules and `BaseClassifierCache`
  implement the literal base winning classifier and prove its extra SHA
  reads are cached by the actual loader, honest requests and public/dummy
  witness decoder. Its suffix preserves the final cache exactly, adding
  no cache-failure charge. The randomized concrete offered-game bound is
  a subsequent composition step. `IdleAcceptedWitness` handles the actual
  no-release witness; the idle term is not an exhaustion probability that
  can simply be discarded.

The [P27 record](../verification/p27.json) records twenty-two individual
kernel replays and the aggregate axiom audit. The complete protocol theorem
is still open. Bare verifier acceptance includes legitimate reuse of a
released signature and cannot have a negligible bound. The final statement
must retain the authorized/released-context branch or exclude it through
an explicitly defined unauthorized-spend predicate. Hash-defined context
equality must not silently be treated as byte-level transaction equality.
Same-game probability assembly, native implementation correspondence,
production randomness/retries and quantum-query scope remain open.

## Joint source comparison and visible acceptance branches

P28 closes additional composition interfaces while preserving the pinned,
unmodified upstream source. The new Lean files are local extension proofs.

- `GeneratedCompletedSource` identifies the actual completed physical cache
  flag and accepted Boolean with their source-view projections.
  `GeneratedSourceComparison` proves the exact joint setup, alpha, terminal,
  beta, outside-table and canonical-answer law. `GeneratedSourceAverage`
  averages the visible-event comparison with the setup guard retained as an
  event. Its exposure term is paid once:
  `(3*(113+Qpre+4)+(Qpost+80068))*upperRate`.
  `GeneratedSourceAcceptance` checks the exact accepted-Boolean/status law;
  this projection alone does not preserve the causal-safety event.
- `BaseClassifierOffered` applies the cached-classifier proof to the actual
  randomized public and dummy programs. The public base budget remains
  `Qpre+Qpost+34`, with no supplied read-provenance premise and no extra
  classifier-failure term. `RecoveredOfferedRequests` derives the same
  supported payload, eleven-request transcript, eight opening indices,
  three tag indices and cap-one arrangement count from the actual generated
  prefix and recovered post source. The idle transcript is empty.
- `RecoveredPatchSource` proves that the public patch applied to the actual
  public-post recovered source equals the actual restored-post source.
  Final-cache consistency, routing and readiness are derived from their
  executions. This source identity is global; the native implementation
  correspondence is still a separate obligation.
- `SourceTypedHistory` projects the actual raw SHA history from the carried
  typed query log, for arbitrary caches without a success or consistency
  premise. It is a function of logged inputs and replies only.
- `SourceVisibleCollision` proves that actual visible receipts inherit raw
  collision safety and identifies the same retained and restored-post logs.
  `RetainedTagDisjoint` excludes a released word equalling an honest root
  tag using actual 32-byte and 60-byte receipts in that visible log. This
  exception uses the existing raw-collision charge, without another
  cryptographic assumption.
- `RetainedSpendClassification` reduces actual accepted bytes to decoded
  base nonderivability, duplicate inputs, equality to the released field
  label, or the retained curve-counting event. `ReleasedContextHistory`
  derives the released context's component coverage, label and
  serializability from its actual preread/sequence receipts.
  `ReleasedContextBinding` then recovers exact `Sighash.Context` equality
  from matching fields, actual coverage and collision safety.
  `ReleasedSpendClassification.accepted` composes these facts into the
  actual completed-verifier dichotomy with exact released-context equality.
  The context contains the BIP143 transaction projection, selected input
  and amount; it does not establish equality of witness/scriptSig bytes or ledger state.

The [P28 record](../verification/p28.json) records fourteen independent leaf
kernel replays and the aggregate axiom audit. Complete protocol soundness
remains open. The remaining central step combines original causal safety,
its visible projection, the actual offered/idle witness adapters and the
curve/window bounds in one unconditional original experiment. Bare verifier
acceptance includes legitimate spending of the released context; the final
security event must retain or explicitly exclude that branch. Production
runtime, ordinary signing/randomness/retries, ledger validity and
quantum-query security remain separate boundaries.

## Fresh-spend reduction and witness-read provenance

P29 adds nineteen independent extension modules; upstream remains an unmodified
commit-pinned dependency. It closes the original-to-visible event transport,
including the freshness restriction, without claiming the remaining final bound.

- `SourcePhysicalSafety` derives visible collision safety and either visible
  no-prediction or the observable post-read coordinate window from the original
  full causal guard. `SourceViewSafety` reconstructs the actual failure flag
  from the carried pre-cache, released position and post labels. Rejected
  second-layer replies are not event parameters.
- `GeneratedCompletedVisible` retains acceptance and this safety event.
  `GeneratedVisibleReduction` transports it over the exact joint sampling law.
  `SpendingNovelty` defines freshness on the actual parsed bytes: distinct
  input outpoints and a prepared BIP143 context different from the released
  context, when one exists. Parsing determinism binds this condition to the
  same accepted report. This is an explicit event restriction, not a theorem
  that bare acceptance is negligible or that the UTXO snapshot is authentic.
- `GeneratedQualifiedAcceptance`, `GeneratedPhysicalNovelty` and
  `GeneratedCompletedNovelty` retain the actual caller value and its freshness
  through verification, completion and the source-view projection.
  `GeneratedFreshReduction.original_bound` therefore starts with the literal
  original accepted-and-fresh experiment and bounds it by the same fresh
  offered and idle events, with one signing factor and one exposure charge.
  Writing `Q = 113+Qpre+4+20*T+Qpost+80068`, it also retains the unconditional
  generated-pool collision, `birthday Q` and `CausalBadBound.charge B Q` terms.
  The exposure term is `(3*(113+Qpre+4)+(Qpost+80068))*upperRate`.
  The idle term is the complete no-release experiment, not the probability
  that the original signing loop is exhausted.
- `OfferedRetainedProbability` derives the actual supported offer's eight
  opening indices, three tag indices and cap-one arrangement facts. It bounds
  the same execution's curve hit or coordinate window. `OfferedRetainedAverage`
  preserves the full offered nonce, payload and word, sampled before the
  independent canonical table, and averages over the original generated setup.
  `OfferedPhaseAlignment` identifies its exact pre and post observations,
  without an assumed good-cache condition or freshly sampled pre-return.
- `RecoveredPatchPreparation` proves that the eleven actual public preparation
  reads produce the intended patch from the same recovered source.
  `RecoveredTagDisjoint` excludes the concrete decoder's equal-tag exception
  using actual generated-root values and visible collision safety.
  `RecoveredWitnessBase` turns the actual restored witness output into the
  original-source base event or this explicit exception. It erases discarded
  verifier instrumentation only in the static original-table winning event.
- `ScriptHashCalls` and `WitnessHashReceipts` prove that all eight literal
  opening hashes occur in accepted Script execution. `WitnessVerifierReceipts`
  carries these receipts through the raw transaction verifier and metadata
  completion. `WitnessDecoderCache` identifies the ordinary and patched
  decoders' complete SHA footprints and proves cache preservation once those
  exact reads are present. Receipt forwarding through the public patch and
  its final composition with the actual accepted witness remain to be joined;
  semantic witness validity alone is not substituted for read provenance.

The [P29 record](../verification/p29.json) records independent leaf kernel
replays, the aggregate build and the namespace-wide standard-axiom audit.
The final remaining security-game step connects the actual offered/idle
accepted-and-fresh events to these public base and retained curve/window
bounds in the same unconditional experiment. Native implementation refinement,
ordinary signing and RNG/retry behavior, efficient simulation, authentic ledger
state and quantum-query security remain explicit boundaries. No new axiom or
assumed target soundness theorem closes them.

## Generated-root provenance and instrumented base bounds

P30 adds twenty-two extension modules. The upstream submodule and all prior
proof sources remain unchanged, apart from imports in the aggregate root.
This checkpoint derives several actual-execution premises needed by the
final soundness assembly; it does not assert the complete original-game bound.

- `GeneratedOfferedRoots`, `RootCacheRetention` and `OfferedRecoveredRoots`
  recover all 113 generated root values from the literal setup loader, the
  offered scan and the restored post. Final cache goodness implies the earlier
  good flags and retains the actual root entries. No whole-oracle agreement
  is supplied as an assumption.
- `OfferedRestoredExecution` identifies the actual indexed source view with
  its restored execution, cache and logs. `OfferedFreshClassification` splits
  actual accepted-and-fresh spending into a coordinate-window event or the
  same accepted evidence with a nonderived witness or a counted curve event.
  `GeneratedFreshClassification` derives its recovered pool and honest prior
  from the generated roots and the exact supported offer's returned payload.
  The two setup naming equalities identify the literal loader and its pool;
  they are reflexive in the generated background, not source-honesty premises.
  `OfferedFreshEvents` identifies the window/count branches with the previously
  bounded experiments, including the actual completion cost.
- `PatchReadForwarding` follows actual SHA receipts through the public patch.
  `AcceptedDecoderCache` uses the real verifier's eight opening receipts to
  prove that the appended nineteen-read decoder preserves the entire cache.
  `CompletedWitnessBase` turns the accepted restored evidence into a winning
  event for the original bounded byte adapter, with explicit honest-prior and
  tag-disjointness inputs. The previous source-disclosure and collision results
  supply these facts; final composition remains to be joined.
- `LabelReplay`, `PhysicalDummyScan`, `IdlePhaseAlignment` and
  `IdlePhysicalExecution` identify the no-release source view with its full
  physical scan and post execution. `IdleBaseProgram` and
  `IdleGeneratedProgram` connect its public pre/post/decoder tree to the
  generated base program, preserving setup and hiding setup-only prior logs.
  `IdleDecoderCache` derives decoder cache preservation from actual completed
  witness receipts. The idle branch remains a full no-release experiment,
  without an exhaustion-probability multiplier.
- `InstrumentedBaseReverse` transports fixed, randomized and fully sampled
  instrumented trees back to the public base game. Terminal-table-dependent
  verification belongs to the proof service, not the public client's input.
  Static execution equality is applied before marginalizing public descriptors;
  a descriptor is retained explicitly rather than recovered from an erased tree.
  `CheckedOfferedTrees.advantage_le` instantiates the numeric base bound with
  public budget `Qpre+Qpost+34`; `CheckedIdleTrees.advantage_le` uses
  `Qpre+Qpost+23`. Honest service, dummy scan and checker/completion work remain
  in the actual proof execution. No static erasure theorem is used to erase
  their effects on a lazy cache or its failure guard.
- `OfferedRequestCache` proves that actual honest disclosure requests preserve
  the cache populated by the generated loader. `GeneratedIdealSetup.roots_law`
  identifies the distribution of the full ordered generated root vector with
  `KeySampling.idealSecrets`. Its continuation and joint laws preserve this
  same vector through all later oracle work. They concern the ideal sampler,
  with an arbitrary permutation distribution and independent uniform offsets;
  they do not refine Python randomness or condition away setup collisions.

The [P30 record](../verification/p30.json) includes individual kernel replays,
source hashes, the aggregate build and the namespace-wide axiom audit. The
next formal step identifies the actual visible offered/idle accepted-and-fresh
events with these instrumented base events, combines the offered curve/window
charge, and applies the existing original-game reduction under one joint
sampling law. Native execution and hash/curve implementation refinement,
ordinary signing and RNG/retry behavior, efficient simulation, authentic ledger
state and quantum-query security remain explicit separate obligations.

## Actual accepted branches and original sampling

P31 connects actual accepted phase executions and transports numeric base
bounds into the original joint sampling law. Upstream remains pinned and
unmodified. Complete protocol soundness is not yet claimed.

- `OfferedPhysicalPrefix` identifies the actual selected physical dummy prefix
  with the carried label scan. `OfferedPreparedExecution` derives public
  preparation, selected-cell readiness and restored/local-patch post equality
  from existing visible goodness. `GeneratedOfferedService` derives honest
  request cache retention and exact returned-request/abort behavior from the
  generated loader. `OfferedBaseProgram` interprets actual honest
  requests and the dynamic generated pool, preserving aborts and prior logs.
  `GeneratedOfferedReplies` identifies actual lifted request results with the
  original source offer; `OfferedProgramAlignment` retains the whole generated
  interpreter observation, including the public-key-selected offer and cache.
- `OfferedTagSafety` places honest root receipts and selected second-layer
  receipts in the same visible history, deriving all nine-by-113 inequalities.
  `RestoredWitnessBase` derives pure replay from actual accepted evidence.
  `GeneratedOfferedWitness.accepted` yields the same-run coordinate-window or
  counted-curve event, or the original-source public decoder base win. This
  base event concerns the post phase; complete-program alignment remains open.
  `GeneratedOfferedProbability` bounds the exact qualified source event by
  its guarded base-win event plus the curve/window charge, then averages over
  the actual source offer. Its base term retains `Qualified` (guard, uncached
  release, visible goodness/safety, acceptance and freshness) together with
  `BaseWin`; those execution facts remain available for complete-program
  alignment. The generated prephase costs `113+Qpre` in this charge.
- `VerifierSuffixEvidence` and `VisibleVerifierSafety` restrict the collision
  exception to the actual checker suffix and exclude it from the actual post
  log, without assuming discarded scan replies are collision-free.
  `IdlePostCompletion`, `IdleCheckedAcceptance` and `IdleSourceBase` connect
  the same completed idle report to the ordinary decoder's base event and
  preserve its cache. `IdleRecoveredRoots` derives actual stored root values.
  `IdleProgramAlignment` identifies the generated public interpreter and
  absorbed physical program, retaining full observations before good-event use.
- `GeneratedBaseSampling` reassembles the alpha-dependent canonical partition
  into `RawTableReduction.independent`, preserving setup, terminal service,
  raw logs and cache. The same generated roots and independent public family
  are retained. `GeneratedBaseBounds` applies concrete offered/idle bounds at
  `Qpre+Qpost+34` and `Qpre+Qpost+23` in the original joint background.
- `GeneratedClientFamilies` packages the original public pre/post client,
  derives its budgets and preserves the original source choice and position
  when marginalizing a public family. `GeneratedSourceEvents` normalizes the
  literal remaining offered/idle masses into actual phase views. Setup
  goodness, safety, original freshness/caller projection and cache exclusion
  remain in these events. Idle mass has no exhaustion-probability multiplier.

The [P31 record](../verification/p31.json) includes individual kernel replays,
source hashes, the aggregate build and the namespace axiom audit. Remaining
assembly connects these exact source events to complete public programs,
retains execution guards in base-win terms and combines the existing charges.
Native implementation/compiler correspondence, ordinary signing, RNG/retries,
efficient simulation, authentic ledger state, concrete-hash assumptions and
quantum-query scope remain explicit boundaries.

## Original accepted-spend numerical soundness

P32 closes the original classical ideal-table experiment's numerical bound.
[`GeneratedSoundness.original_bound`](PQSBImprove/Security/GeneratedSoundness.lean)
starts with the literal `GeneratedPhysicalNovelty.original` execution and the
actual reference-verifier Boolean over returned spending bytes. Its conclusion
has no residual probability mass, event-to-security premise, puzzle-checker
interface or canonical-domain-fit premise. Domain fit is derived from the
four-million-byte bound and the public-key length limit.

Write `P = 113 + Qpre + 4`, `S = Qpost + 80068`, `q = P + S`, and
`Q = q + 20*T`, where `T` is the finite production prefix length. Let
`base(n) = ByteChainSecurity.securityBound(n)`,
`w = (B + 1 - 32) / 2^256`,
`birthday(Q) = Q*(Q-1)/(2*2^256)`,
`alpha = CurveForgerBound.alpha(lengths(level))`, and
`u = SigningRate.upperRate(lengths(level))`.
The exact proved right side, defined in
[`GeneratedSoundnessCharge.total`](PQSBImprove/Security/GeneratedSoundnessCharge.lean), is

```text
Gamma * (base(Qpre + Qpost + 34)
         + (3*P + S)*alpha + q*(20*T + q)*w)
+ base(Qpre + Qpost + 23)
+ (3*P + S)*u
+ GeneratedChain.collisionBound
+ birthday(Q)
+ (Q*Q*w + birthday(Q)).
```

`Gamma < 1 + 2^-117` is the proved source signing-fiber correction. It multiplies
only the offered branch. The two displayed raw birthday terms come from different
proved events: lazy raw-table coupling and observed causal collision. Both are
retained. The idle term is the full unweighted no-release experiment, not signing
exhaustion probability. Honest service, dummy scans and verifier instrumentation
are erased only in the static original-table base event; they remain in executed
caches and in the original query accounting.

The closing chain is explicit:

- `PostDecoderCache`, `RestoredPostDecoder`, `PostDecodedResult` and
  `RestoredDecodedAcceptance` derive real decoded output, full cache preservation
  and public acceptance from the same restored accepted spend.
- `OfferedDecodedExecution` and `GeneratedOfferedAcceptance` connect the actual
  generated honest service, physical dummy prefix, eleven-read preparation and
  decoder. `OfferedVerifiedEvidence` derives its evidence from actual verifier
  success and visible safety. The qualified event is preserved throughout.
- `SourceOfferedBase.cell` connects that actual event to the complete public
  interpreter. `OfferedPublicMarginal` preserves the original supported source
  offer before answer-table sampling. `GeneratedOfferedBound.base_bound` closes
  the original guarded base mass at `Qpre+Qpost+34`.
- `IdleGeneratedAcceptance`, `SourceIdleBase` and `GeneratedIdleBound.idle_bound`
  close the literal original idle mass at `Qpre+Qpost+23`.
  `GeneratedOfferedReduction`, `GeneratedResidualBound` and the final theorem
  combine these with the existing source, exposure, setup and raw-oracle bounds.
- `GeneratedClientSoundness.randomized_bound` averages independently sampled
  client descriptors before setup/tables. Every supported descriptor may adapt its
  pre/post queries to public replies; its budgets hold on sampler support.

This is a theorem about one signing session for the 113-commitment
`AllBlCllllf / 422` construction, levels 55–58, and a finite prefix of the production
nonce schedule. The honest request builder has the proved one-input/one-output
CLI shape; returned candidates are arbitrary raw bytes/index values in the
explicit domain. `Fresh` includes successful parsing/preparation, distinct input
outpoints and, after a release, inequality of the exact prepared BIP143 context
with the released context. It is not raw transaction-byte inequality. The supplied
UTXO snapshot is fixed. The ideal setup uses any independently sampled cell
permutation and independent uniform offsets; no conditioning on successful keygen
or a successful signing attempt is inserted. Table sampling is classical and ideal.

Separate implementation progress proves the actual successful ordinary-signing
branch in `ECDSA.Sign`, including nonce-point reconstruction and numeric low-S
folding. `Generator.RFC6979` supplies concrete 32-byte-key HMAC-SHA256 reference
semantics, ordered K/V transitions, exact finite first-valid-nonce paths and
successful signing correctness. `Curve.SourceJacobian` proves the source's
normalization and doubling formulas against the established affine group law,
including infinity. `Curve.SourceJacobianAdd` covers the exact full/mixed addition
assignments and every exceptional branch, proving representative equivalence
where the optimized coordinates differ by scaling. These are reference/algebraic refinements. They do not assert
Python extraction, hashlib/native execution equivalence, whole honest-witness
acceptance, RFC loop termination or nonce uniformity.

The [P32 record](../verification/p32.json) records individual kernel replays,
source hashes, aggregate build and axiom audit. Full external protocol verification
is still open: native Core/Python/compiler correspondence, production RNG/setup
conditioning and retries, efficient simulation, authentic ledger state,
concrete-hash security assumptions and quantum-query scope require separate results.

## Source integer arithmetic and quantitative certificates

P33 adds eighteen independently authored modules over the same unmodified
upstream pin. The source correspondence here targets the optimized
`implementation-app/qsb2/ecc.py` algorithms; the upstream code remains in the
submodule. These are proved mathematical and integer algorithm semantics, not a
claim that Lean has verified CPython, native libraries or a compiler.

- `SourceScalarWindow` proves the binary and four-bit `_mul_point` branches,
  including actual table construction, present table reads and scalar digits.
  `SourceGeneratorRows` derives all 64 rows and 960 nonzero points from the
  generator order. `SourceBatchInverse` proves the forward-prefix/reverse-inverse
  passes and restoration of original array order. `SourceGeneratorTable` proves
  actual normalization and 15-entry slices; `SourceGeneratorMul` proves the
  low-nibble loop and its early break. Table correctness is a conclusion.
- `SourceIntegerArithmetic` retains every integer remainder, negative intermediate
  subtraction and raw zero test in doubling and full/mixed addition. Canonical
  ranges justify equality with field branches. `SourceIntegerInverse` proves the
  canonical modular inverse's multiplication equation and uniqueness and the
  literal `_affine` assignments. It specifies mathematical modular inverse, not
  the implementation of Python's `pow`.
- `SourceIntegerWindow` lifts the actual variable-point loops to integers.
  `SourceIntegerRows` constructs the integer generator rows; `SourceIntegerBatch`
  maps every reduced prefix/reverse/normalization assignment to the field proof.
  Its totalized cast equality is distinct from the nonzero obligation.
  `SourceIntegerGenerator.inverse_valid` discharges that obligation for the
  actual generated product; `mulGenerator_correct` and `mulGenerator_affine`
  then derive the group result from the constructed integer table and loop.
- `OrdinarySignature` derives the actual public point, valid compressed encoding,
  strict DER parsing, scalar bounds and concrete same-message verification from
  successful finite RFC6979 signing. `OrdinaryWitness` identifies the final
  CODESEPARATOR/BIP143 message and signature slot. `WitnessGates` proves forward
  gate execution. `SourceGate.signed_eight` derives all 32 gate checks plus the
  ordinary CHECKSIG from the actual eight source candidate tests and successful
  encoded results. Its entry stack is the post-selection projection; it does not
  yet prove executable commitment selection or whole honest raw-wire acceptance.

`GeneratedChargeCertificate` proves that the complete P32 charge is finite for
finite budgets and gives an explicit arithmetic majorant. It bounds the finite
assignment family by `226^8`, without enumerating secrets or hash tables. The
source-exposure exponents are conservatively 33, 25, 17 and 9 for levels 55–58;
these concern a different event from forged curve checks and must not be replaced
by the curve-counting exponents. `GeneratedQuantitativeSoundness` applies the bound
to the same original accepted-and-fresh byte event, including independently
sampled clients with support-wise budgets. Its checked example is

```text
level = 55, B = 4,000,000, T = 2^32, Qpre = Qpost = 2^20
Pr[original accepted and fresh bytes] < 2^-10.
```

This is a conservative nonvacuity certificate, not an advertised practical
security level. It retains the actual production-prefix bound, every P32 charge,
the fixed supplied UTXO snapshot and classical ideal setup/hash assumptions.

`ExpectedScriptCost` proves the fixed script has eight HASH160 operations, three
RIPEMD160 operations and 33 signature checks. Every answer path, including early
failure, obeys 283 full typed hash calls or 272 SHA-only compiled calls. The
unchanged raw verifier/report/completion then obey 274/282/340 SHA calls when the
parsed witness script equals the expected bytes. Its accepted-byte theorem keeps
the same actual differing-script SHA collision as the alternative. **This does
not replace the global 80068 budget:** that requires a complete probabilistic
branch reduction. All 58 completion calls are still counted. Bare acceptance
does not imply every forged opening uses SIGHASH_ALL or every requested digest
was previously cached.

The [P33 record](../verification/p33.json) preserves source hashes, independent
module kernel replays, aggregate validation and the unchanged upstream pin.
Native runtime/foreign-library refinement, executable full honest acceptance,
RFC assertion failures and unbounded termination, production RNG/retries,
ledger authenticity and quantum security remain explicit boundaries.

## Honest raw spends and source byte verification

P34 adds twenty-two extension modules over the unchanged upstream pin. The
strongest new forward theorem is
[`HonestSpend.built`](PQSBImprove/Transaction/HonestSpend.lean): the actual successful
first-plan/cap builder output, eight successful source candidate/item results and
successful finite integer/RFC signing imply acceptance of the serialized spending
transaction by **both `verifyConcrete` and `verifyGenerated`**. Script acceptance,
parser success, an independently supplied signing amount and a correct selected
stack are not premises.

The theorem uses the fixed 113-commitment construction at levels 55–58, a valid
ordinary secret, and the single-input/single-output shape with output script at
most 42 bytes. The actual lookup in the supplied UTXO list must return the coin
locking the generated script. The returned coin fixes the amount in the signed
BIP143 context. This local result does not establish ledger authenticity,
unspentness, monetary validity or the rest of transaction/block consensus.

The forward proof follows actual source data:

- `SourceIntegerMul` proves the exported signed-integer modulo/infinity/generator
  dispatch. `SourceIntegerSign` derives the nonce's actual integer x coordinate,
  modular inverse domain, r/s assertion, low-S integers, finite RFC path and exact
  DER/compressed bytes. Every successful integer scalar is in range before
  conversion for serialization. `SourceIntegerWitness` computes the source item
  keys through those same integer loops.
- `WitnessSelectionPrimitives`, `WitnessSelectionLayout` and `WitnessSelection`
  execute all eleven selection stages from the original occurrence-index plan.
  They prove numeric operand bounds, fetches, joins, pool ROLL, opening/tag
  authentication and cleanup, retaining duplicate commitment values.
- `WitnessResources` derives input sizes from the actual items: compressed keys
  have 33 bytes, generated roots 60, tags 32, short signatures the tested length,
  and ordinary signatures at most 73. `WitnessComplete` composes selection and
  the full 33-check tail and proves native witness acceptance, including the actual
  first-plan/cap builder result. The concrete hash composition authenticates
  SHA-derived tags without assuming collision freedom.
- `HonestSerialization` derives canonical decoding, the four-million-byte limit,
  witness order, empty scriptSig, actual UTXO resolution and the same signed
  context from a single serialized transaction. `HonestSpend` composes this
  Boolean equality with constructive full Script acceptance.

Source verifier correspondence has a precise additional scope.
`SourceIntegerVerify` retains the original integer r/s range guard and all
infinity/rejection branches. `SourceIntegerLift` proves modular powers, root
checking and parity selection. `SourceCompressedDecode` preserves success and
rejection for every 33-byte input and derives canonical valid coordinates.
`SourceDER` models checked indexing, truncating slices and the last-byte read:
its syntax permits up to 258 bytes, whereas the reference parser has a 73-byte
limit. Actual accepted scalar ranges imply each canonical payload is at most 33
bytes and discharge that difference. Finally,
[`SourceByteVerify.environment_eq`](PQSBImprove/Generator/SourceByteVerify.lean)
proves exact Boolean equality for arbitrary signature bytes and 33-byte public
keys, retaining the original hash-type byte and sharing the hash implementation.
It is a theorem about the composed `ecc` primitive pipeline. The separate
`model.py.check` wrapper, its failure outcomes/ALL restriction/low-S step,
the 65-byte source uncompressed branch and CPython execution are not silently
identified with this theorem.

Seven query-accounting modules establish actual receipts and cache facts:
`ScriptVerifyCalls`, `WitnessSignatureReceipts`, `WitnessCallProjection`,
`WitnessMessageReceipts`, `MetadataComponentReceipts`, `CheckedMetadataReceipts`
and `MetadataCompletionCache`. Every successful signature call contributes both
SHA256d receipts at its actual parsed hash type. Reference-opening provenance
can derive ALL for the eight original opening slots, which covers all 25 metadata
message addresses. The report independently covers its actual component inputs.
All returned completion addresses then have receipts in the same executed log,
and completion preserves every cache field after arbitrary earlier work.

**The original calls and query budgets are unchanged.** A repeated query is still
a literal query. These facts do not replace the global 80068 or conditional 340
bounds and do not assume bare acceptance forces all openings to ALL. A future
bound on newly sampled cells requires its own reduction while preserving the
original execution history.

The [P34 record](../verification/p34.json) records source hashes, individual kernel
replays, the aggregate audit and public-tree checks. The next forward composition
must derive the eight source tests/items and successful builder directly from
returned nonce-search output. Finite successful RFC paths do not prove unbounded
termination or eliminate source assertion failures. Native runtime/compiler and
Core correspondence, real RNG/setup/retries, efficient simulation, concrete-hash
security assumptions, ledger authenticity and quantum security remain explicit.

## Actual search results, source serialization and query memoization

P35 adds ten independent extension modules over the unchanged upstream pin.
[`SearchSpend.mutable`](PQSBImprove/Transaction/SearchSpend.lean) takes the actual
successful mutable search result and a successful finite ordinary integer/RFC
signing call at its final context. It derives an attempt in the consumed prefix,
the exact returned sequence/locktime, actual source-built witness bytes, and
acceptance by both `verifyConcrete` and `verifyGenerated`. It requires no supplied
candidate-check vector, frames, plan, selected stack, parser success or verifier
success. The previous outpoint and found coin determine the same signed amount
and reconstructed transaction context.

`SearchWitness.checked` extracts all eight source checks and nonzero item results
from the actual returned candidate assignment. It derives the first cap-one tag
plan and the successful deterministic builder. `MutableSearchWitness.selected`
connects that attempt to the actual returned mutable state, preserving the
consumed prefix and the non-nonce transaction fields. Finite search success and
finite ordinary signing success remain conditions; this is not an assertion that
every key/message terminates or avoids the source r/s assertion.

[`SourceSerialization.serialize_eq`](PQSBImprove/Transaction/SourceSerialization.lean)
proves literal source object serialization: signed32 version, signed64 output
values, unsigned32 input index/sequence/locktime, CompactSize64 bounds,
display-order decoded transaction IDs, input-attached witness vectors and the
automatically derived witness flag. Width guards retain packing failure rather
than silently truncating integers. `decode_source` recovers the exact mapped
transaction; witness mode disabled or enabled with only empty witnesses produces
no superfluous marker. These representation domains do not imply monetary validity.
Hex string decoding and CPython/struct execution remain separate.

`SourceHonestSerialization` connects the one-input/one-output source object to the
same honest raw transaction and UTXO-bound verifier. Finally,
[`SourceSpend.checked`](PQSBImprove/Transaction/SourceSpend.lean) constructs and
attaches the actual successful search witness, derives its 45-item/size bounds,
executes the source serializer and concludes both raw checks. No successful
serialization premise or independently selected witness is needed. It retains
source integer domains, empty scriptSig, output script length at most 42, an actual
UTXO lookup and the generated P2WSH lock. The fixed construction uses levels 55–58.

[`SourceModelCheck`](PQSBImprove/Generator/SourceModelCheck.lean) closes the
previously separate `model.py.check` wrapper on compressed 33-byte keys. Its
`Except` result distinguishes empty-signature false, malformed-DER error and
unsupported-hash-type error. Integer `z % N` and `min(s, N-s)` preserve both valid
verification and scalar-range rejection. `successful_iff` identifies `.ok true`
with the actual reference byte check and parsed ALL type; `honest` derives that
result from actual finite integer signing at the same BIP143 context. This does
not identify exceptions with false or cover the 65-byte source key branch.

The query-accounting extension has two parts:

- `WitnessShortReceipts` and `MetadataShortCache` split the actual completion
  list into nine canonical ALL slots, sixteen short-mode slots and at most four
  reported components. Every short-mode/component receipt is already in the
  actual accepted Script/report log without an opening-origin or ALL premise.
  Repeating these slots after arbitrary prior work preserves the entire good
  cache. The canonical part has 18 literal SHA calls; the cached part has at
  most 40. All original calls remain.
- [`MemoizedQueries`](PQSBImprove/Security/MemoizedQueries.lean) uses the pinned
  VCVio caching oracle to construct a public compiler with no private table
  parameter and an empty initial cache. It returns the original result and full
  chronological logical query log. External calls are exactly first misses;
  their length is the number of originally uncached logical inputs. Final cache
  domain and answers are proved, and `public_event` transports the complete
  result/history event under any table sampler. `program_bound_of_footprint`
  turns an all-consistent-table footprint bound into an actual
  `IsTotalQueryBound`, covering every adaptive answer path.

**No smaller global security budget is claimed.** Deriving the fixed verifier's
footprint, handling its failure and different-script branches, and composing this
public compiler into the original probability reduction remain separate work.
The published global 80068 and conditional 340 bounds are unchanged. Keeping
original logical history avoids erasing the receipts needed by later reductions.

All ten new modules pass individual kernel replay and independent review; the
aggregate audit and source hashes are recorded in [P35](../verification/p35.json).
The next implementation step composes actual production signing orchestration,
including source failure/state behavior and untrusted solver-result host checks.
Native Python/Core/hashlib/HMAC/pow/compiler correspondence, real RNG/setup/retries,
efficient simulation, authentic ledger state, concrete-hash security assumptions
and quantum-query security remain explicit. Full external verification is open.

## Complete source signing entry points and public query bounds

P36 adds eleven extension modules. The strongest new forward statements are
[`SourceSigningSpend.bytes_sound`](PQSBImprove/Transaction/SourceSigningSpend.lean)
and [`SolverSigningSpend.bytes_sound`](PQSBImprove/Transaction/SolverSigningSpend.lean).
A single successful endpoint call returns raw bytes that both `verifyConcrete`
and `verifyGenerated` accept. The constructors execute signing and checked source
serialization; they never call either verifier. No separate successful search,
ordinary signature, frame construction, tag plan, packing, parser or acceptance
hypothesis is supplied.

`SourceSigning.run` computes the integer-derived public key before mutable search,
uses the actual returned context, decodes the exact returned assignment, records
the first tag plan's count before frame/signing failures, constructs eight integer
frames, runs finite RFC signing and emits the exact builder wire. Missing keys,
search exhaustion, malformed assignments, plan/cap failures and absent frames or
signatures retain their source state. `complete` proves the returned public-key
length, exact builder result and native acceptance at the actual final state.
The raw endpoint attaches that same witness to the same input and packs the
final nonce fields; round-trip proofs identify the signed and decoded contexts.

`SolverSequence` models the source integer OR with `SEQ_NO_RELATIVE`, including
negative/unbounded parsed integers. `SolverIngress` retains JOB/HIT integer writes,
checks their unsigned32 packing domain, then recomputes the actual source
`try_tx`, nonempty-list guard and `items_ok`. Arbitrary repeated reports are
permitted. Success identifies the exact first host-accepted report, previous
host rejections, consumed report prefix, actual fields and input-zero context;
packing failure is distinct from exhaustion. `SolverSigning` calls the same
source witness body only after host acceptance. Its raw endpoint retains the
actual integer fields, whose width proof comes from the host callback.

Both endpoint theorems retain the fixed 113-commitment levels 55–58 construction,
a valid ordinary secret, checked signed32 version/signed64 output and input
representation domains, empty scriptSig, a single input/output, output script at
most 42 bytes, actual UTXO lookup and the locking script derived from the key that
the program computes. The initial mutable-search context is its reference word
representation; this is not a theorem that Python can pack arbitrary oversized
initial integers. Final serialized fields are checked or proved in range. Native
hex/decimal parsing, subprocess execution, Python/hashlib/compiler correspondence,
source assertion termination and ledger authenticity remain outside these results.

**Solver output correctness and signing distribution are distinct.** Host checks
remove solver correctness from successful-witness acceptance. They do not prove
report coverage, chronology, claimed tries, or that solver selection has the same
law as the fixed finite production-prefix scan in `GeneratedSoundness.original_bound`.
No solver process was executed for these formal results.

Five security modules now derive concrete public memoizer budgets:

| Public program | Proved external SHA budget | Required scope |
| --- | ---: | --- |
| `ExpectedScriptFootprint.program` | 82 | Exact fixed script, bounded witness, all answer/rejection paths. |
| `CheckedMetadataFootprint.program` | 100 | The same actual Script check, report and unchanged completion. |
| `RawExpectedFootprint.program` | 102 | Same raw verifier/report/completion, with the byte-only expected-script property. |

`PrimitiveFootprints` covers the actual scalar/parser failure paths and the shared
component inputs, retaining each parsed hash type. `ScriptCallFootprints` derives
actual call coverage and the 8/3/33 operation maxima. The 82 bound counts at most 8
opening SHA receipts, 8 shared component receipts and 66 actual message receipts.
After successful reporting, the 16 short-mode slots and actual components already
have receipts without any ALL-opening assumption; at most 18 canonical calls are
added. The raw envelope adds at most 2. All bounds hold on every answer path of the
public `OracleComp`, for each fixed terminal/RIPEMD table. `program_eval` preserves
the original result and full chronological logical SHA log, including repeated
calls, while the external transcript contains first misses only.

`RawExpectedFootprint.split_bound` keeps 80068 on differing-script bytes, and
`accepted_bound_or_collision` retains the concrete differing-script SHA collision.
These are program-budget and event-structure theorems, not a completed probability
reduction. **The original final numerical bound still uses 80068, and the original
conditional literal program still has 340 calls.** A separate proof must transport
internal lazy-cache/failed-flag state and collision/prediction receipts between
logical and external execution, then compose the public byte-branch split with
the original probability game. No conditional 102 value is silently substituted.

The [P36 record](../verification/p36.json) records all eleven individual kernel
replays, source hashes, peer reviews and aggregate checks. Next source work
connects the cached streaming-SHA prefilter to the entire mutable loop and models
the actual setup-check aborts. Native implementation correspondence, production
RNG/setup/retry and solver-distribution interfaces, efficient simulation, authentic
ledger state, concrete-hash security and quantum-query security remain explicit.

## Public branch reduction, lazy-cache refinement and source setup

P37 adds eleven independently authored extension modules. The fixed upstream pin
and all prior proof sources remain unchanged.

[`GuardedRawVerifier.program_bound`](PQSBImprove/Security/GuardedRawVerifier.lean)
proves a **uniform 102 external SHA budget** without an expected-script premise.
The public executable byte predicate selects one of two labeled outcomes:

- Expected script: run the proved memoizer, preserving the original raw
  acceptance/report result and complete chronological logical query log.
- Different script: read only the two supplied bounded script inputs using
  `ScriptCollisionProbe`; report a collision only when the inputs differ and their
  actual responses agree. Oversized inputs reject. This branch executes no
  arbitrary witness Script.

`winning_of_accepted` proves that original reference acceptance implies one of
these winning outcomes. Script size in the different branch follows from actual
acceptance. `exceptional_collision` supplies two distinct equal-response inputs
in the guarded program's own external log. The public program is an event-dominating
reduction with a separate collision outcome; it does not equate that outcome with
original verifier acceptance. No collision-finding algorithm or unqueried pair is
assumed.

Four modules connect public memoization to the actual physical SHA machinery:

- `MemoizedState` proves a generic stateful caching refinement with explicit
  invariant, stable successful reads and absorbing failure. `MemoizedDoubleHash`
  discharges those interfaces for the actual factored SHA handler and compiler.
  Failure flags agree on all paths; on good paths the complete original result,
  logical log and every physical cache field agree. Failed return values need
  not agree, so no unconditional failed-state equality is claimed.
- `MemoizedHistory` proves exact query membership and first-access-prefix
  preservation under first-miss filtering. This yields equivalence of raw
  collision, causal prediction and their combined bad event. `bad_bound` charges
  the original logical bad event using the memoizer's proved external budget in
  the original uniform finite SHA-table experiment.
- `MemoizedReceipts` transports those facts through the actual good lazy
  execution and its recovered source, retaining the same original and external
  receipts. It does not assume that arbitrary query deletion preserves prediction.

**At P37, the final original numerical bound still used 80068.** The new guarded program,
state matching and history bounds must be composed with the complete generated
pre/sign/post experiment. Whole-client memoization is proved; a local memoized
suffix after an unchanged query prefix additionally needs a prefix-relative
history result. Offered/idle branches, freshness and every collision/causal charge
must remain in the final assembly. P37 introduces no numeric substitution into
`GeneratedSoundness.original_bound`.

The implementation path also advances:

- [`StreamingNonceSearch`](PQSBImprove/Generator/StreamingNonceSearch.lean) stores
  and reuses the actual SHA compression states for each sequence, copies them and
  appends each locktime/ALL suffix, and executes the mutable prefilter loop.
  `search_eq` preserves the complete return/state, including skipped checks,
  positive-limit writes and natural exhaustion. `signing_eq` preserves the whole
  source-visible signing execution, with its actual key, fields, left and wire.
  [`StreamingSigningSpend.bytes_sound`](PQSBImprove/Transaction/StreamingSigningSpend.lean)
  derives both raw verifier results from one successful streamed byte return;
  `bytes_eq` also preserves every failure. Only the private compression cache is
  projected out of the public result.
- `SourceScriptScan` models the source byte scanner and `count_ops`, including
  skipping pushed payloads; the fixed generated script's parsed count is 201.
  `SourceSetupCheck` models ordered scalar-range, duplicate-commitment, sorted
  signed-gap, parse and opcode-limit failures for the final tagged constructor.
  Generated arithmetic discharges scalar bounds, every adjacent/wraparound gap,
  the actual minimum gap and the width/spread precheck. Its successful source
  script check is exactly commitment-pool injectivity; duplicate failure remains.
- [`SourceSetupGuard`](PQSBImprove/Security/SourceSetupGuard.lean) identifies that
  actual final constructor outcome with the existing generated guard.
  `abort_le` transports the previously proved unconditioned setup collision
  charge without renormalizing or retrying successful keys. The earlier plain
  Lock constructor in `TagLock.generate` remains a distinct follow-on check.

All eleven leaf modules passed kernel replay and peer review; source hashes and
aggregate validation are in [P37](../verification/p37.json). Native
Python/hashlib/struct/compiler/Core extraction and execution remain outside these
mathematical refinements. OS RNG and setup-retry conditioning, solver report
selection distribution, authentic ledger state, efficient complete reductions,
concrete-hash assumptions and quantum-query security remain explicit.

## P38: original-game guarded soundness and solver accounting

P38 is a complete milestone for the **original classical ideal-table game with a
fixed supplied UTXO snapshot**. It adds 17 independent Lean modules and leaves the
upstream commit, dependency manifests and earlier proof modules unchanged.

[`GuardedSoundness.original_bound`](PQSBImprove/Security/GuardedSoundness.lean)
retains the exact original generated setup, physical signing prefix, public
pre/post clients and returned transaction bytes. Its event is actual reference
acceptance **and** the existing prepared-context freshness condition. All residual
event masses are discharged; there is no target-soundness premise.
[`GuardedClientSoundness.randomized_bound`](PQSBImprove/Security/GuardedClientSoundness.lean)
preserves this bound for independently sampled client descriptors with budgets
required only on their sampler's support.

Let `T` be the finite signing-prefix length and `Qpre`, `Qpost` the public client
budgets. The two raw exception terms now use

```text
Qraw = 113 + (Qpre + 4 + 20*T + Qpost) + 102
```

instead of the same expression ending in `80068`. The query difference is exactly
79966. Both birthday contributions remain: one from real/independent lazy-oracle
coupling, the other from the actual observed raw-collision event. The exceptional
script branch is already covered by that causal event and is not charged again.
[`GuardedSoundnessCharge.total_le`](PQSBImprove/Security/GuardedSoundnessCharge.lean)
proves the new total is no larger than the prior total. This change **only** reduces
raw coupling and causal-error budgets. Exposure and retained curve/window terms
still use the original `Qpost + 80068` completion budget; P38 does not substitute
102 into those terms or claim a new practical security level.

The proof chain is explicit:

1. `MemoizedSuffix` preserves query membership, first-access history and causal
   bad events when an unchanged prefix precedes a locally memoized suffix.
   `MemoizedSuffixExecution` restores the complete actual original result,
   logical history and physical cache on good executions.
2. `GuardedPostCompletion` appends the uniform 102-query public verifier to the
   actual caller and dynamically computed pool. `GuardedPostExecution` transfers
   guarded winning, qualification, good cache and external safety to the original
   full completion. The exceptional branch has an actual same-log collision.
3. `GuardedRawReduction` applies the raw coupling before table/setup conditioning.
   `GuardedGeneratedReduction` includes the actual 113-root loader and physical
   nonce scan, then averages the original setup law. Freshness and no-release
   outcomes are preserved.
4. `GeneratedGoodBound` discharges the unchanged offered/idle/source residual using
   the previously proved base and retained-event bounds. `GuardedSoundness`
   combines it with the improved raw reduction.

The source and solver results have separate, explicit scopes:

| Result | Proved scope | Boundary retained |
| --- | --- | --- |
| `SourceBaseSetup`, `SourceGenerateGuard` | The preliminary plain Lock script has parsed count 182; the tagged script has 201. Both ordered checks have exactly the original generated guard/duplicate-abort event, with one unconditioned setup charge. | Native constructor execution, OS RNG and retry conditioning. |
| `SolverReportSchedule` | Arrival-order `take 256`, subsequent sorting, host rejection, process cap reset, finite in-range nonce ranks and batch-rounded work. First host success is preserved under success retention, or sufficient worker coverage/no-overflow/cap conditions. | Native worker completeness and the unbounded source loop. |
| `SolverReportFailure` | A changed selected rank/result entails batch overflow when the stated coverage and cap conditions hold; otherwise the cap exception is retained. Arbitrary result events transfer with that exception. | The probability law of actual adaptive native reports. |
| `PoolHitRate` | The wider eight-gate mathematical pool predicate includes every host success, without tag-plan, arrangement-cap or zero-key filtering. Its whole nine-word uniform probability is bounded using the common translation coordinate. | Native SIMD/CUDA/Metal hashing, scalar arithmetic and hit-predicate refinement. |
| `PoolHitOverflow` | For fixed injective labels into an independent uniform word table, a batch of size `B` overflows with probability at most `choose(B,257) * pPool^257`. A fixed finite batch union is also bounded; batches may overlap. | Adaptive/prequeried/cache-dependent labels, whole-batch lookahead and default batch-size heuristics. |
| `GeneratedFunding` | A public one-query program constructs the exact P2WSH coin script from the generated pool using its actual SHA response, preserving supplied outpoint/amount. | Dynamic-coin probability-game integration and authentic funding/ledger state. |

The pool-hit count deliberately includes candidates later rejected by the host.
The smaller host-acceptance probability cannot simply be used as a native-buffer
arrival bound. Neither the fixed-batch overflow theorem nor the deterministic
scheduler theorem alone proves the default solver's signing distribution or its
raw query transcript. No native solver was executed to establish these results.

The funding distinction also matters: the deterministic transaction theorem is
pointwise in the supplied coins, whereas the original probability experiment
fixes its snapshot before setup and table sampling. A real target locking script
depends on the generated pool and a hash response. Conditioning the fixed-snapshot
theorem on that dependency is invalid; a public returned dynamic coin view must be
carried through completion, freshness and the offered/idle base reductions.

The [P38 verification record](../verification/p38.json) lists all module hashes,
individual kernel replays, the aggregate build/audit and the exact scope. To replay
this milestone after the pinned dependencies are initialized:

```sh
cd lean
lake build +PQSBImprove
lake env leanchecker PQSBImprove.Security.GuardedSoundness
lake env leanchecker PQSBImprove.Security.GuardedClientSoundness
lake env leanchecker PQSBImprove.Security.PoolHitOverflow
cd ..
python3 scripts/p0/audit.py selection
python3 scripts/p0/check_public_tree.py
```

The remaining 14 individual replay commands are listed in the record. The new
proofs introduce no logical axioms, admission, native proof evaluation or skipped
kernel checks. Lean's kernel, standard axioms and imported checking environments
remain in the verification TCB. Concrete-hash security, native runtime/Core
correspondence, authentic ledger state and quantum-query security remain separate.

## What was missing upstream and what is now proved

Upstream `MultiPins113.lean`, in its `StackLayout` introduction, explicitly leaves
the number-versus-digest byte argument and rejection of below-pool selections
unformalized. Our proof supplies both arguments for the specified prefix:

1. `authenticated_remove_skips_numbers` excludes a retained number above the pool
   because its length is at most four bytes and the authenticated digest is twenty
   bytes. This follows from the step rules and length premises, without assuming
   a pool-range restriction on the adversary's ROLL argument.
2. `eleven_hits_of_cleanup` shows that every one of the eleven selections must
   remove an original commitment. Otherwise at least one twenty-byte original
   remains after the 102-item cleanup, contradicting the key length required by
   the second successful signature check. Selection success alone is insufficient;
   the continuation is essential.
3. The numeric schedule and opcode bridges connect those facts to upstream's
   depth-driven pool model. The final theorem quantifies over arbitrary witnesses
   inside our semantics, rather than only the tested witnesses.

This closes a conditional model-refinement gap. It does not establish that all
accepted Core executions satisfy our semantics or that all parameter layouts have
the same schedule. See the [project gap map](../README.md#upstream-gaps-and-what-p0-closes)
for the separate interpreter fix and security-composition gaps.

## Trust register

These entries distinguish theorem premises, implementation correspondence, future
security assumptions, and checking infrastructure. A successful axiom audit means
no unexpected logical axioms were used; it does not remove any of these premises.

| ID | Boundary and evidence | Current status and closure obligation |
| --- | --- | --- |
| T1 | Concrete codec in [ScriptNum.lean](PQSBImprove/ScriptNum.lean) | Closed inside the Lean model: `decode_encode` holds for every integer; numeric reads enforce four bytes, negative zero is decoded as zero, and arithmetic may produce a five-byte result which a later numeric read rejects. `decodeOne_encoded` proves literal-push correspondence for the template range. Core C++ equivalence remains T5. |
| T2 | Concrete hash algorithms in [Hash/Algorithms.lean](PQSBImprove/Hash/Algorithms.lean) | P7 removes hash oracles from the raw-byte checker: SHA256, SHA256d, RIPEMD160 and HASH160 are executable Lean algorithms with padding, schedule and trace proofs. Standard length domains follow from spending limits. The FIPS/design-spec interpretation and universal Core C++ equivalence are separate obligations. Collision branches are explicit; resistance is not assumed by the deterministic theorem. |
| T3 | Key length, [PublicKey.lean](PQSBImprove/Encoding/PublicKey.lean), and [DecodeProofs.lean](PQSBImprove/Curve/DecodeProofs.lean) | P4 proves 33/65-byte envelope length. P6 proves exact in-range coordinate interpretation, compressed/full/hybrid decoder soundness and completeness, and nonzero curve-point construction. Universal correspondence to Core's C parser remains open; direct native-parser differential tests are finite evidence. |
| T4 | Commitment loading and original occurrence indices | Loading is proved for arbitrary typed pools. P7 lifts the same depth transcript to unique `Fin 113` labels and authenticates openings/tags against their selected reference occurrences or exhibits collisions. Repeated commitment values are allowed. Only the older entry-model corollary needs value uniqueness. Python-generator correspondence remains T6. |
| T5 | [Raw transaction soundness](PQSBImprove/Transaction/CountingSoundness.lean) and [resource bounds](PQSBImprove/Segwit/Resources.lean) | P7 composes canonical raw parsing, outpoint/amount/witness association, native P2WSH binding, concrete hashes/curve, all 33 ECV facts and indexed counting. Script, opcode, stack and element limits are proved for the fixed construction. Universal Core acceptance to reference execution is unproved, including flags and optimized native cryptography. Unsupported reference opcodes fail. P36 derives honest raw-spend acceptance from one successful finite signing-and-serialization endpoint for mutable search or host-rechecked solver reports, using exact returned fields/witness and actual UTXO binding. |
| T6 | [Source generator](PQSBImprove/Generator/Refinement.lean), [key model](PQSBImprove/Generator/ReferenceKeys.lean), and [transaction candidate pass](PQSBImprove/Generator/TransactionSearch.lean) | P8 proves arbitrary-payload script refinement. P9 proves scalar-formula/DER and arrangement-cap properties. P11 proves source-shaped four-probe lookup completeness, assignment, first tag planning, digest-cache refinement and zero-key rejection, with finite pinned-source differential evidence. P12 closes optimized tag enumeration and lossless prefilter coverage, exact attempt support and bounded nonce-scan behavior. P13 proves exact capped arrangement counting and an inhabited source assignment family. P14 proves source-shaped mutable transaction writes and the exact returned search result, including limit and exhaustion behavior. P15 proves concrete streaming SHA compression/padding equivalence and the source-shaped copied-prefix/nonce-update digest path. P16 proves source-shaped DER/coordinate serialization and final witness assembly, including exact positions and cap behavior. P32 proves successful ordinary ECDSA signing, concrete HMAC-SHA256 RFC6979 finite-path semantics, and source Jacobian normalization/doubling/addition against the affine group law. P33 derives optimized generator tables, batch normalization and scalar loops through literal integer assignments, exact ordinary DER/key bytes and forward execution of all 33 checks from source candidates. P34 closes complete selection and conditional honest raw acceptance, and proves exact source DER/compressed-key/integer-verifier correspondence for 33-byte keys. P35 derives all source observations from actual successful nonce search, proves the failure-aware model.py.check wrapper and checked-width source transaction serialization, and connects both to raw acceptance. P36 composes source signing, checked solver-report ingress and exact final source serialization into one-success raw acceptance. P37 connects the actual cached streaming-prefilter loop to the full source-visible signing result and serialized endpoint, and identifies final TagLock setup checks with the generated guard. P38 connects the preceding plain Lock setup check to the same generated guard and unconditioned abort event, without a second collision charge. Native hashlib/cryptographic calls, unbounded RFC termination, Python extraction/runtime/compiler correspondence and universal Core refinement remain open. No upstream source is copied or modified. |
| T7 | Concrete counting and classical security composition | Closed for the P32 original finite ideal-table experiment: `GeneratedSoundness.original_bound` connects actual accepted-and-fresh spending bytes to a fully numerical charge. Concrete curve/counting, shared SHA256d/component execution, generated setup, adaptive pre/post queries, exact offered/idle source events and complete public-program base events are composed. No residual probability bound or target-soundness premise remains. `GeneratedClientSoundness.randomized_bound` preserves this result for independently sampled public descriptors with support-wise budgets. The theorem does not establish concrete-hash random-oracle equivalence, native runtime refinement, arbitrary sessions/retries, efficient reduction implementations or quantum-query security. P33 adds a conservative nonvacuity certificate for the same event; it does not substitute the conditional 340-call cost for the global budget. P38 completes that original-game integration: `GuardedSoundness.original_bound` uses 102 only in raw coupling/causal terms, retaining original exposure/retained budgets and both birthday origins. Independent randomized clients are also covered. The fixed-snapshot endpoint does not yet cover an oracle-dependent funded output. See the P32/P33 and P38 sections for exact scope. |
| T8 | Lean 4.36.0, imported environments, audits, and module replays | Trust remains in the kernel and its standard axioms `propext`, `Classical.choice`, and `Quot.sound`, along with the toolchain/artifacts used to check them. Individual `leanchecker` replays use imported environments; they are not a second independent kernel implementation or a fresh replay of every dependency. A Git pin fixes provenance, not correctness. |
| T9 | Positional authentication and [generated keys](PQSBImprove/Generator/ReferenceKeys.lean) | The same actual values authenticate to selected occurrences or expose hash collisions. P8 proves the literal derivability-to-index reduction with explicit exceptions. P9 eliminates duplicate-secret exceptions for generated keys by scalar/DER injectivity. P10 bounds the literal nonderivable base-game event under faithful independent ideal tables. P32 supplies the original bounded classical ideal-table game connection. Concrete hash security, native execution and quantum queries remain separate. |
| T10 | Concrete primes and group order in [Primality.lean](PQSBImprove/ECDSA/Primality.lean), [Field.lean](PQSBImprove/Curve/Field.lean), and [Cardinality.lean](PQSBImprove/Curve/Cardinality.lean) | Closed inside Lean: both coordinate/scalar primes, the generator order, whole curve-group cardinality, scalar module, and generator bijection are proved. No external primality, cofactor, order, or Hasse premise is used. Refinement of optimized native arithmetic remains T5/T6. |
| T11 | UTXO snapshot and ledger state | Complete outpoint matching, first-match lookup, selected amount and witness association are proved. The supplied snapshot is not proved authentic, unique, unspent, or connected to a valid chain. P16 adds an explicit distinct-input-outpoint check and proves its effect on the same decoded transaction; local Script acceptance does not imply that check. Monetary and remaining transaction-wide/block validity checks are outside this local spending checker. The original probability experiment takes a fixed snapshot outside setup/table sampling. A funded target output normally depends on the generated pool and a script-hash query; pointwise deterministic correctness permits that snapshot, but the fixed-snapshot probability theorem cannot be specialized to it by conditioning. P38 models the actual one-query public funding-output constructor; its dynamic-coin security-game integration remains open. |
| T12 | Production key generation and signing search | The ideal setup has any independent permutation distribution and independent uniform separated-cell offsets. Source-shaped DFS, first tag plan, cap-one counting, zero-key filters, actual finite production nonce prefix and adaptive pre/sign/post observation laws are proved. P32 composes them unconditionally, charging setup failure, prequery/postquery exposure, raw coupling and causal events, with one signing-fiber factor below `1+2^-117` on the offered branch. It includes no-release outcomes without an exhaustion-probability multiplier. Reference RFC6979 finite paths and successful low-S ECDSA signing are proved separately. P36 proves accepted-output correctness for arbitrary host-rechecked solver reports. P38 models per-launch arrival-order truncation to 256, subsequent sorting, host rejection and per-process report caps, proving first-success equality under explicit success-retention or coverage/no-overflow hypotheses. The mathematical pool-hit rate includes host-rejected native hits. Worker correctness, overflow accounting in the adaptive cached execution, whole-batch lookahead and the source unbounded loop are not yet identified with the fixed-prefix security experiment. Real RNG/setup-abort conditioning, unbounded retries/termination, other sessions/schedules and native integration remain open. |

The current deterministic claim is: **acceptance by the concrete raw-byte reference
checker either exposes an explicit commitment/script hash collision or yields one
complete authenticated transcript satisfying upstream's concrete-curve counting
predicate.** The transcript includes all 33 ECV facts, exact DER constraints,
separator/hash-type messages, ordinary signature, and selected original indices.
P8 additionally maps the same values to literal upstream verification and
derivability with an honest release. P9 constructs the actual reference keys,
eliminates duplicate-secret cases, identifies the concrete query event and proves
the source-shaped arrangement cap sound.
This is not a theorem about arbitrary Core acceptance, full unforgeability, or
quantum security.

## Explicit interfaces and remaining work

P4 derives hash output width and successful-verification key length from its typed
hash and concrete parsing frontend. The previous generic theorems retain those
explicit premises. The number codec is concrete and its round trip is proved.
This is not a verification of the Python compiler,
Bitcoin Core's parser or cryptographic implementation, or the complete PQSB security game.

P32 closes the original accepted-and-fresh classical ideal-table security-game
composition for one bounded production-prefix signing session. It retains the
actual generated setup, deterministic nonce scan, adaptive pre/post queries,
shared raw SHA execution, all disclosure and no-release branches, and every
proved exposure/setup/raw-collision charge. This does not replace the separate
concrete-hash deterministic reference theorem with an ideal-hash assertion.

The [upstream proof overview](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/pqsb-lean/README.md)
documents its baseline coverage and gaps. Our extensions depend on that pinned,
unmodified source; the new composition and refinement proofs are independently
authored modules. The upstream research is not relabeled as our contribution.

Full external verification remains the acceptance criterion. Continue with:

1. Universal correspondence for the exact Python generator, hash/HMAC calls,
   Core verifier and compiler/runtime paths. P33 proves optimized arithmetic
   through integer source assignments; algebraic and
   source-shaped Lean refinements do not establish execution of foreign source.
2. Carry a public, oracle-dependent funding coin view through the original game,
   actual completion, context freshness and offered/idle numeric base reductions.
   The fixed-snapshot endpoint cannot be reused by conditioning on setup.
3. Refine native solver hit/coverage behavior, charge overflow under the actual
   adaptive cached nonce law, and account for whole-launch work, process caps and
   finite-prefix limits. The P38 mathematical report and fixed-batch bounds are
   foundations for that integration. Optimize the still-conservative exposure
   and retained-event completion budgets only with their own transport proofs.
4. Production RNG and setup-abort/retry distributions, additional signing sessions
   or schedules, and efficient implementation of the finite simulators.
5. Authentic ledger-state integration and quantum-query security. Concrete hash
   resistance and random-oracle modeling must remain explicit security boundaries.

No premise may simply restate the target soundness theorem. Core alignment,
cryptographic assumptions, protocol soundness, and unforgeability must stay distinct.
Quantum-query security and additional schedules need their own results.

The baseline audits covered 825 PQSB theorem constants and 1,064 Introspection
theorem constants. Generated auxiliary theorem declarations are included.
The P0 extension had 170 audited theorem constants, P1 had 285, and P2 had 432.
P3 had 511 audited theorem constants, P4 had 572, and P5 had 684.
P6 had 759, including generated auxiliary declarations. All eight P6 modules
passed individual kernel replay; results are recorded in `verification/p6.json`.
P7 has 1,166 audited theorem constants and 24 passing individual module replays;
its failed namespace-batch tool run is recorded separately in `verification/p7.json`.
P8 has 1,429 audited constants and 12 passing individual module replays; the
namespace-wide checker batch is not used. P9 has 1,665 audited constants and
11 passing individual module replays, including generated-key and cap refinements.
All audited dependencies are limited to
`propext`, `Classical.choice`, and `Quot.sound`. Individual `leanchecker` replays use
the imported environments; they are not independent kernel implementations or
fresh replays of all dependencies. Historical milestone records remain in
[`verification/p0.json`](../verification/p0.json),
[`verification/p1.json`](../verification/p1.json),
[`verification/p2.json`](../verification/p2.json),
[`verification/p3.json`](../verification/p3.json),
[`verification/p4.json`](../verification/p4.json), and
[`verification/p5.json`](../verification/p5.json), and
[`verification/p6.json`](../verification/p6.json), and
[`verification/p7.json`](../verification/p7.json), and
[`verification/p8.json`](../verification/p8.json); this continuation is recorded in
[`verification/p9.json`](../verification/p9.json).
