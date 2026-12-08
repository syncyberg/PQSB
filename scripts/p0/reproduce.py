#!/usr/bin/env python3
"""Reproduce the pinned PQSB Lean projects and retain machine-readable evidence."""

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
PROJECTS = {"pqsb": ROOT / "pqsb-lean", "introspection": ROOT / "Paper/introspection-lean"}
BASELINE = "3580b122962cca4089b92ae11cbd0ab1791682c5"


def run(project, cache, label):
    directory = PROJECTS[project]
    evidence = ROOT / "artifacts/p0" / project / label
    evidence.mkdir(parents=True, exist_ok=False)
    record = {
        "upstream_baseline": BASELINE,
        "git_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "working_tree_status": subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True),
        "sources_sha256": {str(p.relative_to(directory)): hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in sorted(directory.rglob("*.lean")) if ".lake" not in p.parts},
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "project": str(directory.relative_to(ROOT)),
        "toolchain": (directory / "lean-toolchain").read_text().strip(),
        "manifest_sha256": hashlib.sha256((directory / "lake-manifest.json").read_bytes()).hexdigest(),
        "steps": [],
    }
    steps = [("version", ["lake", "env", "lean", "--version"])]
    if cache:
        steps.append(("cache", ["lake", "exe", "cache", "get"]))
    steps.append(("build", ["lake", "build"]))
    if project == "introspection":
        steps.append(("upstream-audit", ["lake", "env", "lean", "Audit.lean"]))
    for name, command in steps:
        print(f"{project}: {name} started", flush=True)
        start = time.monotonic()
        with (evidence / f"{name}.log").open("w") as log:
            result = subprocess.run(command, cwd=directory, stdout=log, stderr=subprocess.STDOUT)
        record["steps"].append({"name": name, "command": command, "exit_code": result.returncode,
                                "seconds": round(time.monotonic() - start, 3)})
        (evidence / "reproduction.json").write_text(json.dumps(record, indent=2) + "\n")
        print(f"{project}: {name} exited {result.returncode}", flush=True)
        if result.returncode:
            return result.returncode
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=PROJECTS)
    parser.add_argument("--cache", action="store_true")
    parser.add_argument("--label", default=datetime.datetime.now(datetime.timezone.utc).strftime("run-%Y%m%dT%H%M%SZ"),
                        help="Evidence subdirectory; an existing directory is rejected")
    arguments = parser.parse_args()
    raise SystemExit(run(arguments.project, arguments.cache, arguments.label))
