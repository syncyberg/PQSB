#!/usr/bin/env python3
"""Audit every theorem in a project namespace, including transitive axioms."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from layout import PROJECTS, check_upstream

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', choices=PROJECTS)
args = parser.parse_args()
check_upstream()
namespace = {'pqsb': 'PQSB', 'introspection': 'Introspection', 'selection': 'PQSBImprove'}[args.project]
project = PROJECTS[args.project]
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
