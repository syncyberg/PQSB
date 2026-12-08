"""Compare generated scalars and DER openings with the pinned Python source.

Entropy calls are replaced by explicit boundary fixtures. This checks the
source formula and encoding, not operating-system randomness or its runtime.
Original source is imported from the unmodified submodule, never copied here.
"""
import ast
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, BASELINE, check_upstream

check_upstream()
sys.path.insert(0, str(APP))
from qsb2 import ecc, p2wsh, p2wsh_tags, predicate


class Captured:
    def __init__(self, scalars, key, limits):
        self.scalars, self.key, self.limits = scalars, key, limits


class EntropyFixture:
    def __init__(self, cells, offsets, spread, key_offset):
        self.cells, self.offsets = cells, offsets
        self.spread, self.key_offset = spread, key_offset
        self.calls = 0
        self.shuffles = 0

    def SystemRandom(self):
        return self

    def shuffle(self, values):
        assert values == list(range(113))
        assert sorted(self.cells) == values
        values[:] = self.cells
        self.shuffles += 1

    def randbelow(self, bound):
        if self.calls < 113:
            assert bound == self.spread
            result = self.offsets[self.calls]
        else:
            assert self.calls == 113 and bound == ecc.N - 1
            result = self.key_offset
        assert 0 <= result < bound
        self.calls += 1
        return result


RUNNER = r'''
import PQSBImprove.Generator.ReferenceKeys
open PQSBImprove PQSBImprove.Selection PQSBImprove.Generator

def hex (bytes : Bytes) : String := String.ofList <| bytes.flatMap fun byte =>
  ["0123456789abcdef".toList[byte.toNat / 16]!, "0123456789abcdef".toList[byte.toNat % 16]!]

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["constants"] =>
      return s!"{KeyMaterial.radius}|{KeyMaterial.lower}|{KeyMaterial.upper}|{KeyMaterial.width}|{KeyMaterial.spread}|{Encoding.scalarOrder}|{PQSB.secpR}"
  | ["opening", cell, offset] =>
      let some cell := cell.toNat? | throw "invalid cell"
      let some offset := offset.toNat? | throw "invalid offset"
      if cellBound : cell < 113 then
        if offsetBound : offset < KeyMaterial.spread then
          let cell : KeyMaterial.Cell := ⟨cell, cellBound⟩
          let offset : KeyMaterial.Offset := ⟨offset, offsetBound⟩
          let signature := ReferenceKeys.signature cell offset
          let parsed := Encoding.parseSignature signature.bytes
          let same := parsed.map fun actual =>
            actual.r == signature.r && actual.s == signature.s && actual.hashType == 1
          return s!"{KeyMaterial.scalar cell offset}|{hex signature.bytes}|{same == some true}"
        else throw "offset outside cell"
      else throw "cell outside pool"
  | _ => throw "unknown request"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match handle (line.dropEnd 1).toString with
    | .ok value => output.putStrLn value
    | .error message => throw (IO.userError message)
'''


def main():
    radius = predicate.bounds(59)[1]
    lower, upper = radius + 1, (ecc.N - 1) // 2 - radius
    width = (upper - lower + 1) // 113
    spread = width - 2 * radius - 1
    constants = [radius, lower, upper, width, spread, ecc.N, predicate.r]
    shuffled = list(range(113))
    random.Random(574).shuffle(shuffled)
    permutations = [list(range(113)), list(reversed(range(113))),
                    list(range(17, 113)) + list(range(17)), shuffled]
    patterns = [[0] * 113, [spread - 1] * 113,
                [0 if i % 2 else spread - 1 for i in range(113)],
                [i * (spread - 1) // 112 for i in range(113)]]
    cases = {}
    batches = 0
    setup_checks = 0
    entropy_calls = 0
    for level in (64, 72, 80, 88):
        limits, count, schedule, joins, cap = p2wsh_tags.LEVELS[level]
        assert (count, schedule, joins, cap) == (113, 'AllBlCllllf', '422', 1)
        for cells in permutations:
            for offsets in patterns:
                fixture = EntropyFixture(cells, offsets, spread, 0 if batches % 2 else ecc.N - 2)
                original_entropy = p2wsh.secrets
                try:
                    p2wsh.secrets = fixture
                    result = p2wsh.Lock.generate.__func__(Captured, limits, 113)
                finally:
                    p2wsh.secrets = original_entropy
                assert fixture.calls == 114 and fixture.shuffles == 1
                assert result.key == fixture.key_offset + 1 and result.limits == limits
                for cell, offset, scalar in zip(cells, offsets, result.scalars, strict=True):
                    expected = f'{scalar}|{ecc.der(predicate.r, scalar).hex()}|true'
                    identity = (cell, offset)
                    assert cases.setdefault(identity, expected) == expected
                if cells == permutations[0] and offsets == patterns[0]:
                    # This invokes the original constructor, setup checks and
                    # script generator on deterministic test-only key material.
                    lock = p2wsh_tags.TagLock(result.scalars, 1, limits, schedule, joins, cap)
                    assert lock.ops() == 201 and all(len(value) == 60 for value in lock.openings)
                    assert len(set(lock.coms)) == 113
                    setup_checks += 1
                entropy_calls += fixture.calls
                batches += 1

    requests = ['constants'] + [f'opening {cell} {offset}' for cell, offset in cases]
    expected = ['|'.join(map(str, constants))] + list(cases.values())
    with tempfile.TemporaryDirectory(prefix='pqsb-key-material-') as directory:
        runner = Path(directory) / 'KeyMaterialRunner.lean'
        runner.write_text(RUNNER)
        result = subprocess.run(['lake', 'env', 'lean', '--run', str(runner)], cwd=ROOT / 'lean',
                                input='\n'.join(requests) + '\n', text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        actual = result.stdout.splitlines()
    failures = []
    if len(actual) != len(expected):
        failures.append({'kind': 'response-count', 'expected': len(expected), 'actual': len(actual)})
    for index, (wanted, got) in enumerate(zip(expected, actual)):
        if wanted != got:
            failures.append({'request': requests[index], 'expected': wanted, 'actual': got})
    source_paths = [APP / 'qsb2' / name for name in ('p2wsh.py', 'p2wsh_tags.py', 'predicate.py', 'ecc.py')]
    tree = ast.parse(source_paths[0].read_text())
    lock_class = next(node for node in tree.body if isinstance(node, ast.ClassDef) and node.name == 'Lock')
    generate = next(node for node in lock_class.body if isinstance(node, ast.FunctionDef) and node.name == 'generate')
    report = {
        'upstream_commit': BASELINE,
        'source_files': [{'path': str(path.relative_to(ROOT)),
                          'sha256': hashlib.sha256(path.read_bytes()).hexdigest()} for path in source_paths],
        'generate_normalized_ast_sha256': hashlib.sha256(ast.dump(generate, include_attributes=False).encode()).hexdigest(),
        'source_generation_batches': batches,
        'source_generated_scalars': batches * 113,
        'controlled_entropy_calls': entropy_calls,
        'native_python_setup_checks': setup_checks,
        'distinct_cell_offset_cases': len(cases),
        'lean_requests': len(requests),
        'constants': dict(zip(('radius', 'lower', 'upper', 'width', 'spread', 'order', 'fixed_r'), map(str, constants))),
        'mismatches': len(failures),
        'failures': failures[:10],
        'scope': 'Finite source/Lean formula and DER comparisons with controlled entropy; no OS RNG, shuffle/randbelow distribution, successful-setup conditioning or Python-runtime proof.'
    }
    print(json.dumps(report, indent=2))
    return bool(failures)


if __name__ == '__main__':
    raise SystemExit(main())
