# PQSBImprove: P0 selection refinement

This package contains our eight selection-proof modules. It imports the original
`PQSB` library from the pinned Git submodule at `../upstream/PQSB/pqsb-lean`.
It does not redefine or copy that library. Upstream results remain in namespace
`PQSB`; our extensions use `PQSBImprove.Selection`.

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
| T1 | `NumberCodec.roundtrip` in [Opcodes.lean](PQSBImprove/Selection/Opcodes.lean) | Assumes `decode (encode n) = n`. Instantiate actual Script-number bytes and prove this law, literal-push correspondence, and compatibility with parser/numeric-read behavior. The four-byte operand limit itself is enforced by our `Step` rules. |
| T2 | `hashSize` in [VerifiedSelection.lean](PQSBImprove/Selection/VerifiedSelection.lean) | Assumes each modeled hash returns twenty bytes. Identify the concrete hash operations and prove their length properties. Hash injectivity, collision resistance, and preimage resistance are not premises of this pool-isolation result. |
| T3 | `SignatureSemantics.key_length` in [ScriptSemantics.lean](PQSBImprove/Selection/ScriptSemantics.lean) | Successful abstract verification is assumed to imply a 33- or 65-byte public key. Derive this implication from the concrete accepted key encodings. No actual DER parser, ECDSA verification, transaction digest, or sighash computation is defined by this interface. |
| T4 | `poolSize`, `digests`, and optional `distinct` in [VerifiedSelection.lean](PQSBImprove/Selection/VerifiedSelection.lean) | The entry stack is assumed to start with 113 twenty-byte commitments. Prove the actual lock pushes establish this state. `pool.Nodup` is required only for the stronger entry-driven corollary; it is not required for the depth-model theorem and is not derived from a hash assumption here. |
| T5 | `Eval` and `Step` in [Opcodes.lean](PQSBImprove/Selection/Opcodes.lean) | These are our definitions, not an imported specification of Core's C++ interpreter. Prove that relevant accepted Core/consensus executions induce an `Eval` derivation, including byte decoding, stack orientation, flags, and the supported instruction subset. The current theorem is an acceptance-to-model implication, not a completeness or honest-signing theorem. |
| T6 | [SourceCertificate.lean](PQSBImprove/Selection/SourceCertificate.lean), [check_source.py](../scripts/p0/check_source.py), and [selection_bounds.py](../tests/selection_bounds.py) | Lean checks a literal encoding; Python checks selected fixtures and finite test cases. The Python checker/parser, fixture extraction, runtime, and native consensus verifier remain external evidence. A verified generator/parser connection would be needed for universal source-to-model correspondence. Passing 22 cases does not prove interpreter equivalence. |
| T7 | Upstream algebra and abstract security models | Future composition must connect complete Script/DER/sighash behavior to `ECV`, instantiate concrete curve facts and `ForgerBound`/`Simulatable`, and justify the base-scheme and random-oracle assumptions. Those security premises are not discharged by this structural prefix lemma. |
| T8 | Lean 4.36.0, imported environments, audits, and module replays | Trust remains in the kernel and its standard axioms `propext`, `Classical.choice`, and `Quot.sound`, along with the toolchain/artifacts used to check them. Individual `leanchecker` replays use imported environments; they are not a second independent kernel implementation or a fresh replay of every dependency. A Git pin fixes provenance, not correctness. |

The meaningful claim today is: **given the stated interfaces and an accepted
execution in our opcode semantics, the upstream pool model returns the same
selected commitments.** It is not yet a claim about arbitrary real Bitcoin
transaction acceptance, full unforgeability, or quantum security.

## Explicit interfaces and remaining work

The number codec round trip, hash output lengths, and public-key length implied by
successful signature verification remain explicit semantic interfaces. This is not
a verification of the Python compiler, Bitcoin Core's parser or cryptographic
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

For subsequent work, first connect the concrete byte/Script interfaces to the
current prefix result and extend through the complete ECDSA blocks to `ECV`.
Then instantiate and compose the concrete security game for a fixed parameter
choice. Quantum-query security and additional schedules need their own results.

The baseline audits covered 825 PQSB theorem constants and 1,064 Introspection
theorem constants. Generated auxiliary theorem declarations are included.
Our extension is audited separately and currently has 170 audited theorem constants;
all audited dependencies are limited to
`propext`, `Classical.choice`, and `Quot.sound`. Individual `leanchecker` replays use
the imported environments; they are not independent kernel implementations or
fresh replays of all dependencies. Current results and source hashes are in
[`verification/p0.json`](../verification/p0.json).
