"""Check the pinned generator's symbolic payload template against the Lean model.

The source functions are read from the unmodified submodule, never copied into
this repository. Python AST extraction, its runtime and the symbolic wrapper are
external validation, not a kernel-verified Python frontend or interpreter.
The separate Lean theorem quantifies over arbitrary commitment/public-key bytes.
"""
import ast
import builtins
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
from qsb2 import p2wsh_tags as tags
from qsb2 import script


class Hole:
    """Opaque payload: only its public length is available to the generator."""
    def __init__(self, name, size):
        self.name, self.size = name, size

    def __len__(self):
        return self.size

    def __bytes__(self):
        raise TypeError('The generator inspected an opaque payload')

    def __eq__(self, other):
        return isinstance(other, Hole) and (self.name, self.size) == (other.name, other.size)

    def __repr__(self):
        return f'Hole({self.name!r}, {self.size})'


class SymbolicBytes:
    def __init__(self, parts=()):
        self.parts = tuple(parts)

    def __add__(self, other):
        if isinstance(other, SymbolicBytes):
            return SymbolicBytes(self.parts + other.parts)
        if isinstance(other, Hole):
            return SymbolicBytes(self.parts + (other,))
        if isinstance(other, (bytes, bytearray)):
            return SymbolicBytes(self.parts + tuple(other))
        raise TypeError(f'Unexpected concatenation: {type(other).__name__}')

    def __iadd__(self, other):
        return self + other

    def __radd__(self, other):
        if isinstance(other, (bytes, bytearray)):
            return SymbolicBytes(tuple(other) + self.parts)
        raise TypeError(f'Unexpected reverse concatenation: {type(other).__name__}')

    def __mul__(self, count):
        if not isinstance(count, int):
            raise TypeError('Unexpected repetition count')
        return SymbolicBytes(self.parts * count)


def symbolic_bytes(value=()):
    return value if isinstance(value, SymbolicBytes) else SymbolicBytes(builtins.bytes(value))


generator_path = APP / 'qsb2/p2wsh_tags.py'
helper_path = APP / 'qsb2/script.py'
generator_tree = ast.parse(generator_path.read_text())
helper_tree = ast.parse(helper_path.read_text())


def function(tree, name):
    found = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == name]
    assert len(found) == 1, f'Expected one source function {name}'
    return found[0]


source_node = function(generator_tree, 'script_of')
helper_namespace = dict(script.__dict__)
helper_namespace['bytes'] = symbolic_bytes
push_node = function(helper_tree, 'push')
exec(compile(ast.Module(body=[push_node], type_ignores=[]), str(helper_path), 'exec'), helper_namespace)
namespace = dict(tags.__dict__)
namespace.update(bytearray=SymbolicBytes, bytes=symbolic_bytes, push=helper_namespace['push'])
exec(compile(ast.Module(body=[source_node], type_ignores=[]), str(generator_path), 'exec'), namespace)
symbolic_script = namespace['script_of']

RUNNER = r'''
import PQSBImprove.Generator.Refinement
open PQSBImprove PQSBImprove.Selection PQSBImprove.Generator

def hex (bytes : Bytes) : String := String.ofList <| bytes.flatMap fun byte =>
  ["0123456789abcdef".toList[byte.toNat / 16]!, "0123456789abcdef".toList[byte.toNat % 16]!]

def parseHex (value : String) : Except String Bytes := do
  if value = "-" then return []
  let chars := value.toList.toArray
  if chars.size % 2 != 0 then throw "odd hex length"
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw "invalid hex"
  let mut result := []
  for i in [:chars.size / 2] do
    let high ← digit chars[2*i]!
    let low ← digit chars[2*i+1]!
    result := UInt8.ofNat (16*high+low) :: result
  return result.reverse

def require (message : String) : Option α → Except String α
  | some value => .ok value
  | none => .error message

def number (value : String) : Except String Nat :=
  require "invalid natural" value.toNat?

def result (value : Option Bytes) : Except String String :=
  require "generator rejected input" (value.map hex)

def eventText : Source.Event → String
  | .tag group above => s!"T,{group},-1,{above},-1"
  | .lookup group copy above position => s!"l,{group},{copy},{above},{position}"
  | .free above position => s!"f,-1,-1,{above},{position}"

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["plan"] =>
      let planning ← require "planning failed" Source.plan
      return String.intercalate ";" (planning.events.map eventText)
  | ["selection"] => result (Source.selection 113 8)
  | ["gates", first] => result (Source.gateList (Segwit.limits (← number first)))
  | ["number", value] => result (Source.number (← number value))
  | ["script", first, pub, pool] =>
      let payload ← parseHex pool
      if payload.length != 2260 then throw "pool width"
      let commitments := (List.range 113).map fun i => (payload.drop (20*i)).take 20
      result (Source.script commitments (← parseHex pub) (Segwit.limits (← number first)))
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

events, groups, position_count = tags.events('AllBlCllllf', '422')
expected_events = ';'.join(','.join(str(-1 if field is None else field) for field in event)
                           for event in events)
requests = ['plan', 'selection'] + [f'gates {first}' for first in range(55, 59)]
requests += [f'number {value}' for value in range(256)]
expected = [expected_events, None] + [None] * 4 + [script.num(value).hex() for value in range(256)]

# Concrete execution is additional finite validation, distinct from the opaque
# payload template and the universally quantified Lean refinement theorem.
rng = random.Random(0x50515342)
fixtures = []
for first in range(55, 59):
    for width in (0, 1, 20, 33, 65, 75):
        commitments = [bytes(rng.randrange(256) for _ in range(20)) for _ in range(113)]
        pub = bytes(rng.randrange(256) for _ in range(width))
        requests.append(f'script {first} {pub.hex() or "-"} {b"".join(commitments).hex()}')
        expected.append(tags.script_of(commitments, pub, (first,) + (59,) * 7, 'AllBlCllllf', '422').hex())
        fixtures.append((first, width))

with tempfile.TemporaryDirectory(prefix='pqsb-generator-') as directory:
    runner = Path(directory) / 'Runner.lean'
    runner.write_text(RUNNER)
    proc = subprocess.run(['lake', 'env', 'lean', '--run', str(runner)], cwd=ROOT / 'lean',
                          input='\n'.join(requests) + '\n', text=True, capture_output=True, timeout=180)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    actual = proc.stdout.splitlines()

assert len(actual) == len(expected), (len(actual), len(expected))
failures = [(i, want, got) for i, (want, got) in enumerate(zip(expected, actual))
            if want is not None and want != got]
selection = bytes.fromhex(actual[1])
gates = {first: bytes.fromhex(actual[first - 55 + 2]) for first in range(55, 59)}

template_digests = []
template_failures = []
for first in range(55, 59):
    for width in range(76):
        holes = [Hole(f'commitment:{i}', 20) for i in range(113)]
        pub = Hole('public-key', width)
        extracted = symbolic_script(holes, pub, (first,) + (59,) * 7, 'AllBlCllllf', '422')
        assert isinstance(extracted, SymbolicBytes)
        wanted = tuple(part for hole in reversed(holes) for part in (20, hole))
        wanted += tuple(selection + gates[first]) + ((width, pub) if width else (0,)) + (0xac,)
        if extracted.parts != wanted:
            template_failures.append((first, width))
        serialized = [({'hole': part.name, 'bytes': part.size} if isinstance(part, Hole) else part)
                      for part in extracted.parts]
        template_digests.append({'first': first, 'public_key_bytes': width,
                                 'template_sha256': hashlib.sha256(json.dumps(serialized).encode()).hexdigest()})

functions = [(generator_path, generator_tree, name) for name in ('events', 'script_of')]
functions += [(helper_path, helper_tree, name) for name in ('push', 'num', 'encode_num')]
certificates = [{'source': str(path.relative_to(ROOT)), 'function': name,
                 'normalized_ast_sha256': hashlib.sha256(ast.dump(function(tree, name),
                     include_attributes=False).encode()).hexdigest()} for path, tree, name in functions]

print(json.dumps({
    'upstream_commit': BASELINE,
    'source_files': [{'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
                     for path in (generator_path, helper_path)],
    'source_functions': certificates,
    'events': events, 'copy_positions': groups, 'position_count': position_count,
    'selection_with_cleanup_hex': selection.hex(),
    'gate_sequences_hex': {str(first): value.hex() for first, value in gates.items()},
    'symbolic_templates': len(template_digests), 'opaque_commitments_per_template': 113,
    'numeric_domain_cases': 256, 'concrete_scripts': len(fixtures), 'lean_requests': len(requests),
    'mismatches': len(failures) + len(template_failures), 'failures': failures[:10],
    'template_failures': template_failures[:10], 'template_certificates': template_digests,
    'formal_theorem': 'PQSBImprove.Generator.script_eq_fullBytes',
    'scope': 'Universal Lean source-model payload refinement plus externally extracted symbolic templates; '
             'Python AST extraction, runtime and symbolic instrumentation are not formally verified; no Core C++ refinement'
}, indent=2))
raise SystemExit(bool(failures or template_failures))
