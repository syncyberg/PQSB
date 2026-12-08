#!/usr/bin/env python3
"""Reject private paths, local metadata, and non-English CJK prose in the public Git index."""
import json
from pathlib import Path
import re
import subprocess
import sys

from layout import BASELINE, ROOT, check_upstream
PRIVATE_PARTS = {'jcbase', 'artifacts', '.git', '.ssh', '.lake', 'target', 'node_modules', '__pycache__'}
PRIVATE_NAMES = {'LOCK.json', 'DEPOSIT.key.json', 'key.json', 'KEY.json', 'credentials.json', '.DS_Store'}
DOCUMENT_SUFFIXES = {'.md', '.txt', '.rst', '.adoc', '.tex', '.bib', '.html'}
CJK = re.compile(r'[\u3400-\u9fff]')
# The upstream launchd example uses YOU as an explicit placeholder.
LOCAL_HOME = re.compile(r'/(?:Users|home)/(?!YOU/)[A-Za-z0-9_.-]+/')
PRIVATE_KEY = re.compile(r'-----BEGIN (?:OPENSSH |RSA |EC |DSA |ENCRYPTED )?PRIVATE KEY-----')
TOKEN = re.compile(r'\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}|AKIA[A-Z0-9]{16})\b')


def audit():
    entries = subprocess.check_output(['git', 'ls-files', '--stage', '-z'], cwd=ROOT).decode().split('\0')
    issues = []
    documents = 0
    files = 0
    submodules = []
    for entry in filter(None, entries):
        metadata, name = entry.split('\t', 1)
        mode, oid, stage = metadata.split()
        if stage != '0':
            issues.append({'path': name, 'reason': 'unresolved index entry'})
            continue
        if mode == '160000':
            submodules.append({'path': name, 'commit': oid})
            if name != 'upstream/PQSB' or oid != BASELINE:
                issues.append({'path': name, 'reason': 'unexpected submodule pin'})
            continue
        files += 1
        path = Path(name)
        suffix = path.suffix.lower()
        if path.parts[0] in {'Paper', 'pqsb-lean', 'pqai-btc-everything', 'upstream'}:
            issues.append({'path': name, 'reason': 'vendored upstream content outside its gitlink'})
        if (set(path.parts) & PRIVATE_PARTS or path.name in PRIVATE_NAMES
                or path.name.startswith(('id_rsa', 'id_ed25519'))
                or path.name.startswith('.env') and path.name not in {'.env.example', '.env.sample'}
                or name.endswith(('.pem', '.p12', '.pfx', '.key', '.key.json', '.lock.json', '.credentials.json', '.pyc', '.olean'))):
            issues.append({'path': name, 'reason': 'excluded file category'})
        data = subprocess.check_output(['git', 'show', ':' + name], cwd=ROOT)
        try:
            content = data.decode('utf-8')
        except UnicodeDecodeError:
            continue
        if suffix in DOCUMENT_SUFFIXES:
            documents += 1
            if CJK.search(content):
                issues.append({'path': name, 'reason': 'CJK prose in publication documentation'})
        for pattern, reason in ((LOCAL_HOME, 'machine-specific home path'),
                                (PRIVATE_KEY, 'private key material'), (TOKEN, 'credential-like token')):
            if pattern.search(content):
                issues.append({'path': name, 'reason': reason})
    if len(submodules) != 1:
        issues.append({'path': 'upstream/PQSB', 'reason': 'expected one pinned upstream submodule'})
    try:
        check_upstream()
    except SystemExit as error:
        issues.append({'path': 'upstream/PQSB', 'reason': str(error)})
    result = {'tracked_files': files, 'submodules': submodules,
              'text_documents_checked': documents, 'issues': issues}
    print(json.dumps(result, indent=2))
    return bool(issues)


if __name__ == '__main__':
    sys.exit(audit())
