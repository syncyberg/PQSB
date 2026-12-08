"""Compare the independently modeled capped search with pinned source functions.

Original Python functions and upstream fixture values are extracted in place.
This finite source/runtime check is separate from the universal Lean cap-soundness
theorem; it is not a verified Python frontend or interpreter.
"""
import ast
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, BASELINE, check_upstream

check_upstream()
source_path = APP / 'qsb2/p2wsh_tags.py'
source = source_path.read_text()
tree = ast.parse(source)
names = ['events', '_prep', 'join', 'arrangements']
nodes = [next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == name)
         for name in names]
namespace = {'GROUPS': 'ABCD'}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(source_path), 'exec'), namespace)

RUNNER = r'''
import PQSBImprove.Generator.ArrangementSearch
open PQSBImprove.Generator.ArrangementSearch

def natural (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error "invalid natural"

def entries (text : String) : Except String (List (Fin 113)) := do
  if text.isEmpty then return []
  (text.splitOn ",").mapM fun part => do
    let value ← natural part
    if valid : value < 113 then return ⟨value, valid⟩ else throw "entry out of range"

def process (line : String) : Except String Nat := do
  match line.splitOn "|" with
  | [cap, openings, tags] =>
      return arrangements (← entries openings) (← entries tags) (← natural cap)
  | _ => throw "expected cap|openings|tags"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match process line.trimAscii.toString with
    | .ok result => output.putStrLn (toString result)
    | .error message => throw (IO.userError message)
'''

fixtures_path = ROOT / 'upstream/PQSB/pqsb-lean/PQSB/MultiPins113.lean'
fixtures_source = fixtures_path.read_text()
fixtures = {}
for name, _, values in re.findall(
        r'def (tagExample(?:Tags)?|tagVec\d+(?:Tags)?) : Fin (\d+) → Fin 113 := !\[([^\]]+)\]',
        fixtures_source):
    fixtures[name] = [int(value.strip()) for value in values.split(',')]

cases = []
for name in ['tagExample'] + [f'tagVec{index:02}' for index in range(1, 22)]:
    fallback = {'tagVec01': [0, 1, 4], 'tagVec17': [0, 2, 4]}.get(name, [0, 1, 2])
    cases.append((name, fixtures[name], fixtures.get(name + 'Tags', fallback)))

for name in ['tagExample', 'tagVec03', 'tagVec19', 'tagVec21']:
    openings, tags = fixtures[name], fixtures[name + 'Tags']
    cases.extend([
        (name + '_reversed', list(reversed(openings)), list(reversed(tags))),
        (name + '_duplicate_opening', openings[:-1] + openings[:1], tags),
        (name + '_duplicate_tag', openings, tags[:2] + tags[:1]),
        (name + '_overlap', openings, tags[:2] + openings[:1]),
    ])

rng = random.Random(113422)
for index in range(12):
    values = rng.sample(range(113), 11)
    cases.append((f'random_{index:02}', values[:8], values[8:]))
cases.extend([('empty', [], []), ('missing_opening', fixtures['tagExample'][:7], fixtures['tagExampleTags'])])

requests, expected, records = [], [], []
for name, openings, tags in cases:
    full = namespace['arrangements'](113, 'AllBlCllllf', '422', openings, tags)
    for cap in [0, 1, 2, 5]:
        value = namespace['arrangements'](113, 'AllBlCllllf', '422', openings, tags, cap)
        assert value == min(cap + 1, full), (name, cap, value, full)
        requests.append('|'.join([str(cap), ','.join(map(str, openings)), ','.join(map(str, tags))]))
        expected.append(value)
        records.append({'case': name, 'cap': cap, 'uncapped_source_count': full, 'expected': value})

with tempfile.TemporaryDirectory(prefix='pqsb-arrangement-search-') as temporary:
    runner = Path(temporary) / 'Runner.lean'
    runner.write_text(RUNNER)
    result = subprocess.run(['lake', 'env', 'lean', '--run', str(runner)], cwd=ROOT / 'lean',
                            input='\n'.join(requests) + '\n', text=True, capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    actual = [int(line) for line in result.stdout.splitlines()]

assert len(actual) == len(expected), (len(actual), len(expected))
mismatches = [dict(record, actual=value) for record, value in zip(records, actual)
              if value != record['expected']]
report = {
    'upstream_commit': BASELINE,
    'source_file': str(source_path.relative_to(ROOT)),
    'source_sha256': hashlib.sha256(source_path.read_bytes()).hexdigest(),
    'function_ast_sha256': {node.name: hashlib.sha256(
        ast.dump(node, include_attributes=False).encode()).hexdigest() for node in nodes},
    'fixture_source_sha256': hashlib.sha256(fixtures_path.read_bytes()).hexdigest(),
    'cases': len(cases), 'lean_requests': len(requests), 'mismatches': mismatches,
    'records': records,
    'scope': 'Finite extracted-source/runtime comparison; universal cap acceptance soundness is proved separately in Lean.',
}
print(json.dumps(report, indent=2))
if mismatches:
    raise SystemExit(1)
