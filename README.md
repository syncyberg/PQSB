# PQSB Improve

Independent proof extensions and validation tools for
[EspressoSystems/PQSB](https://github.com/EspressoSystems/PQSB).
The original PQSB paper, implementations, benchmarks, and two Lean formalizations
are upstream work. They are included only through the Git submodule
[`upstream/PQSB`](upstream/PQSB), pinned to
`3580b122962cca4089b92ae11cbd0ab1791682c5`.

## Repository boundaries

| Path | Contents and provenance |
| --- | --- |
| `upstream/PQSB/` | Unmodified upstream repository, pinned by the parent Git tree |
| `lean/` | Our independent `PQSBImprove` Lean package, depending on upstream `pqsb` by local path |
| `patches/` | Our proposed implementation changes, stored as patches against the pinned upstream commit |
| `tests/` | Our regression and Bitcoin Core differential checks |
| `scripts/p0/` | Our reproduction, axiom-audit, source-certificate, and publication checks |
| `verification/p0.json` | Portable verification results and source provenance |

The upstream paper is at
[`upstream/PQSB/Paper/introspection-pqsb.pdf`](upstream/PQSB/Paper/introspection-pqsb.pdf).
The original Lean projects are
[`upstream/PQSB/pqsb-lean`](upstream/PQSB/pqsb-lean) and
[`upstream/PQSB/Paper/introspection-lean`](upstream/PQSB/Paper/introspection-lean).
Their history, authorship, and license remain with the upstream repository.
See its [license and exclusions](upstream/PQSB/LICENSE); this repository does not
relicense upstream material. No new paper has been written in this project.

## Current P0 improvements

- An opcode-level Lean refinement of the 113-commitment `AllBlCllllf / 422`
  selection prefix, cleanup, and first two signature checks to the upstream pool model.
- A proposed four-byte Script-number limit fix for Python PICK/ROLL, represented by
  [`patches/pick-roll-number-limit.patch`](patches/pick-roll-number-limit.patch).
- Reproducible builds, axiom audits, source-byte checks, and 22 numeric boundary cases
  checked against Bitcoin Core.

The [formalization overview](lean/README.md) states the exact proof boundary and
remaining assumptions. These results improve proof coverage and model consistency;
they do not constitute a complete PQSB security proof or a performance improvement.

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
python3 scripts/p0/check_public_tree.py
```

The baseline test expects the six known upstream model/Core mismatches; the patched
test requires zero. The patch is applied to an automatically removed temporary
workspace under ignored `artifacts/p0/`. The submodule itself stays unmodified.
The scripts reject an uninitialized, dirty, or incorrectly pinned upstream checkout.
Raw build logs and private `jcbase` notes remain local and ignored. Documentation is
maintained in English.

The dependency is pinned by a Git commit, not a tracking branch. Updating it requires
reviewing the new upstream revision, rerunning the checks, and committing the changed
gitlink and provenance together. The initial public snapshot remains in Git history;
this layout replaces its vendored upstream files with the explicit dependency.
