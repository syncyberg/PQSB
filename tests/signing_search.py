"""Compare the source-shaped assignment DFS with pinned TagLock.assign.

The original method is extracted in place. Controlled plan callbacks expose
backtracking, rejection and first-choice order independently of solve_tags.
This is finite source/runtime evidence, not a Python interpreter proof or a
validation of the production plan callback or signing distribution.
"""
import ast
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import APP, BASELINE, check_upstream

check_upstream()
source_path = APP / 'qsb2/p2wsh_tags.py'
source = source_path.read_text()
tree = ast.parse(source)
tag_lock = next(node for node in tree.body if isinstance(node, ast.ClassDef) and node.name == 'TagLock')
method = next(node for node in tag_lock.body if isinstance(node, ast.FunctionDef) and node.name == 'assign')
namespace = {}
exec(compile(ast.Module(body=[method], type_ignores=[]), str(source_path), 'exec'), namespace)

RUNNER = r'''
import PQSBImprove.Generator.SigningSearch
open PQSBImprove.Generator.SigningSearch

abbrev Candidate := Nat × Bool

def natural (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error "invalid natural"

def candidate (text : String) : Except String Candidate := do
  match text.splitOn "," with
  | [entry, sign] => return (← natural entry, (← natural sign) != 0)
  | _ => throw "expected entry,negative"

def choices (text : String) : Except String (List (List Candidate)) := do
  if text == "_" then return []
  (text.splitOn "/").mapM fun row =>
    if row == "-" then pure [] else (row.splitOn ";").mapM candidate

def checked (mode seed : Nat) (picked : List Candidate) : Bool :=
  let total := (picked.map Prod.fst).sum
  if mode == 0 then false else if mode == 1 then true
  else total % 5 == seed % 5 && decide ((total / 5) % 3 ≤ 1)

def showResult (result : Option (List Candidate)) : String :=
  match result with
  | none => "none"
  | some values => "some:" ++ String.intercalate ";"
      (values.map fun value => toString value.1 ++ "," ++ if value.2 then "1" else "0")

def process (line : String) : Except String String := do
  match line.splitOn "|" with
  | [mode, seed, rows] =>
      return showResult (assign Prod.fst (checked (← natural mode) (← natural seed)) (← choices rows))
  | _ => throw "expected mode|seed|rows"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match process line.trimAscii.toString with
    | .ok result => output.putStrLn result
    | .error message => throw (IO.userError message)
'''


def plan(mode, seed):
    def evaluate(entries):
        total = sum(entries)
        if mode == 0 or mode == 2 and total % 5 != seed % 5:
            return None
        return {}, [], 0 if mode == 1 else (total // 5) % 3
    return evaluate


def encode_rows(rows):
    return '/'.join(';'.join(f'{entry},{int(negative)}' for entry, negative in row) or '-'
                    for row in rows) if rows else '_'


def encode_result(result):
    if result is None:
        return 'none'
    return 'some:' + ';'.join(f'{entry},{int(sign == -1)}' for entry, sign in result)


cases = [
    ('no_positions', []),
    ('empty_positions', [[] for _ in range(8)]),
    ('singletons', [[(index, False)] for index in range(8)]),
    ('repeated_entry', [[(0, False)] for _ in range(8)]),
    ('backtrack_entry', [[(0, False), (1, True)], [(0, True)]]
        + [[(index, False)] for index in range(2, 8)]),
    ('sign_first_choice', [[(index, False), (index, True)] for index in range(8)]),
    ('duplicate_candidates', [[(index, True), (index, True)] for index in range(8)]),
    ('late_missing', [[(index, False)] for index in range(7)] + [[]]),
]
rng = random.Random(11342211)
for number in range(80):
    rows = [[(rng.randrange(12), bool(rng.randrange(2))) for _ in range(rng.randrange(1, 4))]
            for _ in range(8)]
    cases.append((f'random_{number:02}', rows))

requests, expected, records = [], [], []
for number, (name, rows) in enumerate(cases):
    for mode in [0, 1, 2]:
        owner = SimpleNamespace(h=len(rows), cutoff=1, plan=plan(mode, number))
        original = [[(entry, -1 if negative else 1) for entry, negative in row] for row in rows]
        result = namespace['assign'](owner, original)
        requests.append(f'{mode}|{number}|{encode_rows(rows)}')
        expected.append(encode_result(result))
        records.append({'case': name, 'mode': mode, 'expected': expected[-1]})

with tempfile.TemporaryDirectory(prefix='pqsb-signing-search-') as temporary:
    runner = Path(temporary) / 'Runner.lean'
    runner.write_text(RUNNER)
    completed = subprocess.run(['lake', 'env', 'lean', '--run', str(runner)], cwd=ROOT / 'lean',
                               input='\n'.join(requests) + '\n', text=True, capture_output=True)
    if completed.returncode:
        raise RuntimeError(completed.stdout + completed.stderr)
    actual = completed.stdout.splitlines()

assert len(actual) == len(expected), (len(actual), len(expected))
mismatches = [dict(record, actual=result) for record, result in zip(records, actual)
              if result != record['expected']]
report = {
    'upstream_commit': BASELINE,
    'source_file': str(source_path.relative_to(ROOT)),
    'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'method': 'TagLock.assign',
    'candidate_fixtures': len(cases),
    'plan_modes': 3,
    'lean_requests': len(requests),
    'mismatches': mismatches,
    'scope': 'Controlled public plan callbacks; exact DFS result/order comparison. No solve_tags, entropy, first-found nonce distribution or runtime proof.',
}
destination = ROOT / 'artifacts/p11-signing-search-tests.json'
destination.parent.mkdir(exist_ok=True)
destination.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
assert not mismatches
