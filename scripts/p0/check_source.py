#!/usr/bin/env python3
"""Check the Lean opcode certificate against the pinned Python lock generator."""
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / 'pqai-btc-everything/implementation-app'
sys.path.insert(0, str(APP))
from qsb2 import p2wsh_tags as tags
from qsb2.script import OP_2DROP, OP_CODESEPARATOR, parse

cert = ROOT / 'pqsb-lean/PQSB/Selection/SourceCertificate.lean'
source = cert.read_text()
match = re.search(r'def sourceSelectionBytes : List UInt8 :=\s*\[([^]]*)\]', source)
assert match is not None, 'missing literal certificate'
expected = bytes(int(n.strip()) for n in match.group(1).split(','))
records = []
for level in (64, 72, 80, 88):
    limits, n, schedule, joins, _ = tags.LEVELS[level]
    assert (n, schedule, joins) == (113, 'AllBlCllllf', '422')
    # Public dummy commitments and key; no vault or signing material is created.
    commitments = [bytes([i]) * 20 for i in range(n)]
    script = tags.script_of(commitments, bytes(33), limits, schedule, joins)
    offset = n * 21
    instructions = list(parse(script[offset:]))
    selection = bytearray()
    index = 0
    while instructions[index][0] != OP_2DROP:
        selection.extend(instructions[index][1])
        index += 1
    assert bytes(selection) == expected, f'level {level}: opcode certificate differs'
    assert all(op == OP_2DROP for op, _ in instructions[index:index + 51])
    gate = bytearray()
    for op, encoded in instructions[index + 51:]:
        if op == OP_CODESEPARATOR:
            break
        gate.extend(encoded)
    expected_gate = bytes([0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 1, limits[0], 0x88, 0x78, 0xad])
    assert bytes(gate) == expected_gate
    records.append({'level': level, 'selection_bytes': len(selection), 'cleanup_items': 102,
                    'first_gate_limit': limits[0], 'gate_hex': gate.hex(), 'script_bytes': len(script)})
record = {'source': str((APP / 'qsb2/p2wsh_tags.py').relative_to(ROOT)),
          'source_sha256': hashlib.sha256((APP / 'qsb2/p2wsh_tags.py').read_bytes()).hexdigest(),
          'selection_sha256': hashlib.sha256(expected).hexdigest(),
          'selection_hex': expected.hex(), 'levels': records}
print(json.dumps(record, indent=2))
