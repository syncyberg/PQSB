# PQSBImprove: P0 selection refinement

This package contains our eight selection-proof modules. It imports the original
`PQSB` library from the pinned Git submodule at `../upstream/PQSB/pqsb-lean`.
It does not redefine or copy that library. Upstream results remain in namespace
`PQSB`; our extensions use `PQSBImprove.Selection`.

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
at levels 64, 72, 80, and 88. Other schedules are outside this certificate.

## Explicit interfaces and remaining work

The number codec round trip, hash output lengths, and public-key length implied by
successful signature verification remain explicit semantic interfaces. This is not
a verification of the Python compiler, Bitcoin Core's parser or cryptographic
implementation, the rest of the ECDSA blocks, or the complete PQSB security game.

The next boundary is the full SegWit ECDSA block and its connection to `ECV`, including
opening-to-position correspondence, DER parsing, BIP143/sighash behavior, and final
stack conditions. Instantiating the abstract security game, matching the signer's
nonce distribution, quantum-query security, and other schedules remain separate work.
The [upstream proof overview](../upstream/PQSB/pqsb-lean/README.md) documents its own
baseline coverage and gaps.

The baseline audits covered 825 PQSB theorem constants and 1,064 Introspection
theorem constants. Generated auxiliary theorem declarations are included.
Our extension is audited separately; all audited dependencies are limited to
`propext`, `Classical.choice`, and `Quot.sound`. Individual `leanchecker` replays use
the imported environments; they are not independent kernel implementations or
fresh replays of all dependencies. Current results and source hashes are in
[`verification/p0.json`](../verification/p0.json).
