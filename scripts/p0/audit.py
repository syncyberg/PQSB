#!/usr/bin/env python3
"""Audit every theorem in a project namespace, including transitive axioms."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', choices=['pqsb', 'introspection'])
args = parser.parse_args()
namespace = 'PQSB' if args.project == 'pqsb' else 'Introspection'
project = ROOT / ('pqsb-lean' if args.project == 'pqsb' else 'Paper/introspection-lean')
source = '''import NAMESPACE
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "NAMESPACE." && info.isTheorem then
      let axioms ← collectAxioms name
      let forbidden := axioms.filter fun n =>
        !([`propext, `Classical.choice, `Quot.sound].contains n)
      unless forbidden.isEmpty do
        throwError "Unexpected axioms for {name}: {forbidden}"
      logInfo m!"{name}: {axioms}"
      count := count + 1
  logInfo m!"AUDIT_OK {count} theorems; only propext, Classical.choice, Quot.sound"
'''.replace('NAMESPACE', namespace)
with tempfile.TemporaryDirectory(prefix='pqsb-p0-audit-') as tmp:
    path = Path(tmp) / 'AuditAll.lean'
    path.write_text(source)
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=project)
    raise SystemExit(result.returncode)
