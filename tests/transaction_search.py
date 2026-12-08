"""Compare TagLock.try_tx output and digest-miss trace with its Lean model.

Extract pinned methods in place and control only matches/plan. This validates
source traversal, cache, early failure and original-position assignment on
finite fixtures. It is not a Python runtime proof or a distribution argument.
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
tag_lock = next(node for node in ast.parse(source).body
                if isinstance(node, ast.ClassDef) and node.name == 'TagLock')
methods = [node for node in tag_lock.body
           if isinstance(node, ast.FunctionDef) and node.name in {'assign', 'try_tx'}]
namespace = {}
exec(compile(ast.Module(body=methods, type_ignores=[]), str(source_path), 'exec'), namespace)

RUNNER = r'''
import PQSBImprove.Generator.TransactionSearch
open PQSBImprove.Generator.TransactionSearch

abbrev Candidate := Nat × Bool

def natural (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error "invalid natural"

def candidate (text : String) : Except String Candidate := do
  match text.splitOn "," with
  | [entry, sign] => return (← natural entry, (← natural sign) != 0)
  | _ => throw "expected entry,negative"

def choices (text : String) : Except String (List (List Candidate)) :=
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
  | [mode, seed, lengthText, rowText] =>
      let lengths ← (lengthText.splitOn ",").mapM natural
      let rows ← choices rowText
      if rows.length != 8 || lengths.length != 8 then throw "expected eight positions"
      let result := tryTx (fun coordinate => 100 + coordinate.val)
        (fun position _ _ => rows[position.val]!) Prod.fst
        (checked (← natural mode) (← natural seed))
        (sourceOrder fun position => lengths[position.val]!)
      return showResult result.1 ++ "|" ++ String.intercalate ","
        (result.2.queries.map fun coordinate => toString coordinate.val)
  | _ => throw "expected mode|seed|lengths|rows"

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


def encode_result(result):
    if result is None:
        return 'none'
    return 'some:' + ';'.join(f'{entry},{int(sign == -1)}' for entry, sign in result)


rng = random.Random(11342212)
cases = []
for number in range(96):
    if number < 8:
        rows = [[(position, False)] for position in range(8)]
        rows[number] = []
    elif number < 16:
        rows = [[(position, False), (position, True)] for position in range(8)]
    else:
        rows = [[(rng.randrange(12), bool(rng.randrange(2))) for _ in range(rng.randrange(1, 4))]
                for _ in range(8)]
    lengths = ([55 + number % 4] + [59] * 7 if number < 24
               else [rng.randrange(30, 60) for _ in range(8)])
    cases.append((f'case_{number:02}', rows, lengths))

requests, expected, records = [], [], []
for number, (name, rows, lengths) in enumerate(cases):
    for mode in [0, 1, 2]:
        digest_calls, match_calls = [], []
        original = [[(entry, -1 if negative else 1) for entry, negative in row] for row in rows]

        def digest(index, script, amount):
            assert index == 0 and amount == 4242
            coordinate = script[0]
            digest_calls.append(coordinate)
            return 100 + coordinate

        def matches(after, before, limit):
            position = before - 100
            assert after == before + 1 and limit == lengths[position]
            match_calls.append(position)
            return original[position]

        owner = SimpleNamespace(h=8, cutoff=1, plan=plan(mode, number), D=lengths,
                                script=bytes(range(9)), codes=list(range(9)), matches=matches)
        owner.assign = lambda candidates: namespace['assign'](owner, candidates)
        result = namespace['try_tx'](owner, SimpleNamespace(bip143_digest=digest), 4242)
        assert len(digest_calls) <= 9 and len(set(digest_calls)) == len(digest_calls)
        sorted_positions = sorted(range(8), key=lambda position: lengths[position])
        assert match_calls == sorted_positions[:len(match_calls)]
        row_text = '/'.join(';'.join(f'{entry},{int(sign)}' for entry, sign in row) or '-'
                            for row in rows)
        requests.append(f'{mode}|{number}|' + ','.join(map(str, lengths)) + '|' + row_text)
        expected.append(encode_result(result) + '|' + ','.join(map(str, digest_calls)))
        records.append({'case': name, 'mode': mode, 'expected': expected[-1]})

with tempfile.TemporaryDirectory(prefix='pqsb-transaction-search-') as temporary:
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
    'methods': ['TagLock.try_tx', 'TagLock.assign'],
    'candidate_and_limit_fixtures': len(cases),
    'plan_modes': 3,
    'lean_requests': len(requests),
    'mismatches': mismatches,
    'scope': 'Controlled matches and plan callbacks; exact output and digest-miss order, stable length ties, early empty rejection, and original-position assignment. No concrete hash, Python runtime or signing-distribution proof.',
}
destination = ROOT / 'artifacts/p11-transaction-search-tests.json'
destination.parent.mkdir(exist_ok=True)
destination.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
assert not mismatches
