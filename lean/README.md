# PQSBImprove: concrete prefix refinement

This package contains our selection proofs and concrete byte-execution extensions.
It imports the original
`PQSB` library from the pinned Git submodule at `../upstream/PQSB/pqsb-lean`.
It does not redefine or copy that library. Upstream results remain in namespace
`PQSB`; our extensions use the `PQSBImprove` namespace.

## Integration with the upstream projects

[`ModelBridge.lean`](PQSBImprove/Selection/ModelBridge.lean) imports upstream
`PQSB.MultiPins113`. Its `regroup_poolRun` theorem equates our eleven-selection
schedule with upstream `PQSB.tagPoolRunDepth`; the checked-prefix theorem then
uses this bridge. With `pool.Nodup`, upstream `PQSB.tagPoolRun_of_depth` also gives
the entry-driven `PQSB.tagPoolRun` result. We preserve those upstream definitions.

The independent upstream `introspection-lean` package supplies abstract security
theorems. It is not imported by this extension, and no theorem here instantiates
`Introspection.Script.Construction.unforgeable`. The current bridge ends at a
pool-model result, before the concrete security-game composition.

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
so upstream Lean sources are loaded directly from the submodule.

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

`PQSBImprove.Bytecode.loaded_prefix_refines` is the strongest new theorem. Given
`pool : Fin 113 → Fin 20 → UInt8`, an arbitrary witness, a supported limit, and
successful execution of `lockPrefixBytes pool limit`, it returns an actual
selection execution and the same eleven selected commitments in upstream
`tagPoolRunDepth`. The witness is not assumed well formed or honestly generated.
The theorem does not merely assert the existence of an unrelated pool-model run.
It has no caller-supplied number codec and no assumption about a preloaded stack.

The remaining cryptographic interfaces are explicit: `Crypto.hash` must always
return twenty bytes, and `Crypto.verify = true` must imply a 33- or 65-byte key.
Neither interface asserts that ECDSA or a concrete hash implementation is verified.
The parser rejects unsupported instructions, including instructions needed after
this prefix; it is not a complete Bitcoin interpreter. Resource/flag enforcement,
CODESEPARATOR state, and transaction context are outside this executable subset.

The proof is compositional: individual encoded operations decode correctly, then
lists of operations, commitment pushes, and the fixed prefix are composed. All
proof terms are checked by Lean's kernel; no `native_decide`, new axiom, or `sorry`
is used. This reduces open semantic interfaces, not the size of Lean's kernel TCB.

`python3 tests/bytecode.py` checks the concrete implementation against upstream
numeric encoding and Bitcoin Core numeric cases. It also executes valid and
mutated loaded prefixes using explicitly synthetic crypto. These tests are not
proofs or cryptographic tests. One positive case intentionally omits the ordinary
signature: the prefix still succeeds because the final CHECKSIG has not run.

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
| T2 | `hashSize` in [VerifiedSelection.lean](PQSBImprove/Selection/VerifiedSelection.lean) | Assumes each modeled hash returns twenty bytes. Identify the concrete hash operations and prove their length properties. Hash injectivity, collision resistance, and preimage resistance are not premises of this pool-isolation result. |
| T3 | `SignatureSemantics.key_length` in [ScriptSemantics.lean](PQSBImprove/Selection/ScriptSemantics.lean) | Successful abstract verification is assumed to imply a 33- or 65-byte public key. Derive this implication from the concrete accepted key encodings. No actual DER parser, ECDSA verification, transaction digest, or sighash computation is defined by this interface. |
| T4 | Commitment loading in [CommitmentLoading.lean](PQSBImprove/CommitmentLoading.lean) | `loaded_prefix_refines` derives the entry stack by executing pushes for arbitrary `Fin 113 → Fin 20 → UInt8` inputs. Pool size and item length follow from the typed construction; preloaded-stack layout is no longer a premise. Mapping actual generator inputs to this typed construction remains T6. Pool uniqueness is still required only for the entry-model corollary. |
| T5 | Executable bytes to `Eval` in [BytecodeSoundness.lean](PQSBImprove/BytecodeSoundness.lean) and [PrefixCertificate.lean](PQSBImprove/PrefixCertificate.lean) | The Lean parser/interpreter-to-opcode implication is proved for the certified prefix. Core acceptance to this Lean execution is still open, including consensus flags, resource bounds, concrete crypto, and transaction context. Unsupported opcodes fail in this restricted interpreter. This is soundness, not a completeness or honest-signing theorem. |
| T6 | Source and differential checks in [check_source.py](../scripts/p0/check_source.py) and [bytecode.py](../tests/bytecode.py) | Lean proves literal encoding/decoding and commitment loading; Python checks selected upstream generator fixtures and finite runtime cases. Python, fixture extraction, test runners, and the native verifier remain external evidence. Universal Python-generator correspondence is not proved. Synthetic crypto in prefix tests carries no cryptographic assurance. |
| T7 | Upstream algebra and abstract security models | Future composition must connect complete Script/DER/sighash behavior to `ECV`, instantiate concrete curve facts and `ForgerBound`/`Simulatable`, and justify the base-scheme and random-oracle assumptions. Those security premises are not discharged by this structural prefix lemma. |
| T8 | Lean 4.36.0, imported environments, audits, and module replays | Trust remains in the kernel and its standard axioms `propext`, `Classical.choice`, and `Quot.sound`, along with the toolchain/artifacts used to check them. Individual `leanchecker` replays use imported environments; they are not a second independent kernel implementation or a fresh replay of every dependency. A Git pin fixes provenance, not correctness. |

The meaningful claim today is: **given the stated interfaces and an accepted
execution of our concrete loaded-prefix bytes, the upstream pool model returns
the same commitments selected in that execution.** It is not yet a claim about
arbitrary real Bitcoin
transaction acceptance, full unforgeability, or quantum security.

## Explicit interfaces and remaining work

Hash output lengths and public-key length implied by successful signature
verification remain explicit semantic interfaces. The number codec is now concrete
and its round trip is proved. This is not a verification of the Python compiler, Bitcoin Core's parser or cryptographic
implementation, the rest of the ECDSA blocks, or the complete PQSB security game.

The next boundary is the full SegWit ECDSA block and its connection to `ECV`, including
opening-to-position correspondence, DER parsing, BIP143/sighash behavior, and final
stack conditions. Instantiating the abstract security game, matching the signer's
nonce distribution, quantum-query security, and other schedules remain separate work.
The [upstream proof overview](https://github.com/EspressoSystems/PQSB/blob/3580b122962cca4089b92ae11cbd0ab1791682c5/pqsb-lean/README.md) documents its own
baseline coverage and gaps.

The companion upstream project already proves an abstract Script security theorem
and capped retry reductions. Its README explicitly says that the Script theorem
has not been composed with the commitment and PQSB counting bounds. Its models
also use classical queries, specified random-oracle distributions, and bounded
signing/retry behavior. Matching the real signer's nonce generation and search
distribution, addressing the uncapped limit, and treating quantum queries are
separate obligations. The upstream Monte Carlo acceptance/work estimates and
other schedules are not upgraded to formal certificates by this extension.

Full soundness is the next acceptance criterion: every accepted spend of the fixed
construction must supply the same authenticated openings and positions, all required
`ECV` facts under the correct transaction messages, DER length constraints, and the
final stack/ordinary-signature condition. An existential pool run alone does not meet
that criterion. Prioritize these obligations in this order:

1. Extract opening-to-position correspondence and all four checks in each ECDSA
   block, retaining the exact execution transcript.
2. Connect byte-level DER/key parsing and CODESEPARATOR/BIP143/sighash behavior to
   upstream `ECV`; include all eight positions and the final CHECKSIG/clean-stack rule.
3. Prove or explicitly delimit the Core-to-Lean and Python-generator correspondence.
4. Instantiate the abstract security construction and compose its bounds for a
   fixed parameter set, stating cryptographic and distributional premises.

No premise may simply restate the target soundness theorem. Core alignment,
cryptographic assumptions, protocol soundness, and unforgeability must stay distinct.
Quantum-query security and additional schedules need their own results.

The baseline audits covered 825 PQSB theorem constants and 1,064 Introspection
theorem constants. Generated auxiliary theorem declarations are included.
The P0 extension had 170 audited theorem constants. The current extension is
audited separately and has 285 audited theorem constants, including generated
auxiliary declarations. Its result is recorded in `verification/p1.json`.
All audited dependencies are limited to
`propext`, `Classical.choice`, and `Quot.sound`. Individual `leanchecker` replays use
the imported environments; they are not independent kernel implementations or
fresh replays of all dependencies. Historical P0 results remain in
[`verification/p0.json`](../verification/p0.json); this continuation is recorded in
[`verification/p1.json`](../verification/p1.json).
