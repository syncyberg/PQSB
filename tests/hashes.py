"""Concrete hash reference functions compared with hashlib and pinned Core C++.

The C++ wrapper is compiled in a temporary directory from the existing pinned
bitcoinconsensus dependency. These finite comparisons validate transcribed
constants, rounds, padding, and streaming behavior; they are not a universal
native-refinement proof or cryptographic-resistance evidence.
"""
import hashlib
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts/p0'))
from layout import check_upstream

check_upstream()
rng = random.Random(1134227)


def ripemd(data):
    return hashlib.new('ripemd160', data).digest()


def expected(data):
    sha = hashlib.sha256(data).digest()
    return '|'.join(value.hex() for value in
                    [sha, hashlib.sha256(sha).digest(), ripemd(data), ripemd(sha)])


known = {
    b'': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
          '9c1185a5c5e9fc54612808977ee8f548b2258d31'),
    b'abc': ('ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
             '8eb208f7e05d987a9b044a8e98c6b087f15a0bfc'),
    b'a' * 1_000_000: ('cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0',
                       '52783243c1697bdbe16d37f97f68f08325dc1528'),
}
for data, (sha, rmd) in known.items():
    assert hashlib.sha256(data).hexdigest() == sha
    assert ripemd(data).hex() == rmd

cases = list(known)
cases += [b'a', b'message digest', b'abcdefghijklmnopqrstuvwxyz',
          b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789',
          b'1234567890' * 8,
          b'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq']
for size in list(range(131)) + [191, 192, 193, 255, 256, 257, 511, 512, 513,
                              1023, 1024, 1025, 4095, 4096, 4097, 65536]:
    cases.append(bytes(size))
    cases.append(bytes([255]) * size)
    cases.append(bytes(i % 256 for i in range(size)))
for _ in range(96):
    cases.append(rng.randbytes(rng.randrange(4097)))
cases = list(dict.fromkeys(cases))
answers = [expected(data) for data in cases]

padding_cases = [rng.randbytes(size) for size in range(257)]
padding_answers = []
for data in padding_cases:
    middle = data + b'\x80' + bytes((55 - len(data)) % 64)
    padding_answers.append('|'.join((middle + (len(data) * 8).to_bytes(8, endian)).hex()
                                    for endian in ['big', 'little']))

requests = [f'all {data.hex()}' for data in cases]
requests += [f'pad {data.hex()}' for data in padding_cases]
proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/HashRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=600)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
all_answers = answers + padding_answers
assert len(actual) == len(all_answers), (len(actual), len(all_answers), proc.stderr)
failures = [(i, len(cases[i]) if i < len(cases) else len(padding_cases[i - len(cases)]), want, got)
            for i, (want, got) in enumerate(zip(all_answers, actual)) if want != got]

NATIVE_SOURCE = r'''
#include <crypto/sha256.h>
#include <crypto/ripemd160.h>
#include <iostream>
#include <string>
#include <vector>

static int digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
static void hex(const unsigned char* data, size_t size) {
    static const char* digits = "0123456789abcdef";
    for (size_t i = 0; i < size; ++i) std::cout << digits[data[i] >> 4] << digits[data[i] & 15];
}
template <typename H> static void stream(H& hash, const std::vector<unsigned char>& data) {
    // Exercise the buffering implementation with writes crossing block edges.
    size_t position = 0, iteration = 0;
    const size_t sizes[] = {1, 55, 8, 64, 65, 3, 128};
    while (position < data.size()) {
        size_t count = sizes[iteration++ % 7];
        if (count > data.size() - position) count = data.size() - position;
        hash.Write(data.data() + position, count);
        position += count;
    }
}
int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.size() % 2) return 2;
        std::vector<unsigned char> data(line.size() / 2);
        for (size_t i = 0; i < data.size(); ++i) {
            int a = digit(line[2 * i]), b = digit(line[2 * i + 1]);
            if (a < 0 || b < 0) return 3;
            data[i] = 16 * a + b;
        }
        unsigned char sha[32], double_sha[32], rmd[20], hash160[20];
        CSHA256 sha_state;
        stream(sha_state, data);
        sha_state.Finalize(sha);
        CSHA256().Write(sha, 32).Finalize(double_sha);
        CRIPEMD160 rmd_state;
        stream(rmd_state, data);
        rmd_state.Finalize(rmd);
        CRIPEMD160().Write(sha, 32).Finalize(hash160);
        hex(sha, 32); std::cout << '|'; hex(double_sha, 32); std::cout << '|';
        hex(rmd, 20); std::cout << '|'; hex(hash160, 20); std::cout << '\n';
    }
}
'''
cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
sources = sorted((cargo_home / 'registry/src').glob(
    '*/bitcoinconsensus-0.106.0+26.0/depend/bitcoin/src/crypto/sha256.cpp'))
assert len(sources) == 1, 'Build the pinned bitcoinconsensus dependency first.'
core = sources[0].parent.parent
with tempfile.TemporaryDirectory(prefix='pqsb-hashes-') as workspace:
    workspace = Path(workspace)
    source, binary = workspace / 'oracle.cpp', workspace / 'oracle'
    source.write_text(NATIVE_SOURCE)
    command = shlex.split(os.environ.get('CXX', 'c++')) + [
        '-std=c++17', '-O2', '-I', str(core), str(source), str(core / 'crypto/sha256.cpp'),
        str(core / 'crypto/ripemd160.cpp'), '-o', str(binary)]
    proc = subprocess.run(command, text=True, capture_output=True, timeout=90)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    proc = subprocess.run([str(binary)], input='\n'.join(data.hex() for data in cases) + '\n',
                          text=True, capture_output=True, timeout=90)
    assert proc.returncode == 0, proc.stdout + proc.stderr
native = proc.stdout.splitlines()
assert len(native) == len(answers)
native_failures = [(i, len(cases[i]), want, got)
                   for i, (want, got) in enumerate(zip(answers, native)) if want != got]

print(json.dumps({
    'hash_messages': len(cases), 'algorithms_per_message': 4,
    'lean_hash_checks': 4 * len(cases), 'lean_padding_checks': 2 * len(padding_cases),
    'lean_requests': len(requests), 'native_hash_checks': 4 * len(cases),
    'known_vector_messages': len(known), 'maximum_message_bytes': max(map(len, cases)),
    'mismatches': len(failures) + len(native_failures),
    'failures': failures[:10], 'native_failures': native_failures[:10],
    'native_reference': 'Pinned bitcoinconsensus 0.106.0+26.0 portable Core SHA256/RIPEMD160 with split writes',
    'scope': 'Finite reference-algorithm, padding and native-streaming comparisons; no universal native refinement or cryptographic resistance claim',
}, indent=2))
raise SystemExit(bool(failures or native_failures))
