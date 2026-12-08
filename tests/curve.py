"""Concrete key decoding against Python arithmetic and pinned libsecp256k1.

The native parser oracle is linked temporarily against the same static library
already built for the pinned Core consensus verifier. It compares acceptance
and exact coordinates directly; signature failure is not treated as a parsing
oracle. Separate real-signature transactions cover consensus integration.
Concrete Lean ECDSA and its byte frontend are also compared with independent
affine Python arithmetic and the native signature verifier. These are finite
tests, not a proof of Core refinement, hash correctness, or curve group order.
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
from layout import APP, check_upstream

check_upstream()
sys.path.insert(0, str(APP))
from qsb2 import ecc
from qsb2.script import push
from qsb2.tx import Input, Tx

requests, expected, raw_cases, raw_expected = [], [], [], []
core_requests, core_expected = [], []
native_signature_requests, native_signature_expected = [], []
counts = {'raw_decode': 0, 'raw_valid': 0, 'raw_invalid': 0, 'direct_envelope': 0,
          'core_positive': 0, 'core_negative': 0, 'scalar_verify': 0,
          'signature_frontend': 0, 'scalar_positive': 0, 'scalar_negative': 0,
          'frontend_positive': 0, 'frontend_negative': 0}
signature_categories = {}
rng = random.Random(1134226)


def decode_envelope(header, x_bytes, y_bytes):
    """Independent range, curve-equation, and parity specification."""
    if len(x_bytes) != 32:
        return None
    x = int.from_bytes(x_bytes, 'big')
    if x >= ecc.P:
        return None
    rhs = (pow(x, 3, ecc.P) + 7) % ecc.P
    if y_bytes is None:
        if header not in (2, 3):
            return None
        y = pow(rhs, (ecc.P + 1) // 4, ecc.P)
        if y * y % ecc.P != rhs:
            return None
        if y % 2 != header % 2:
            y = (-y) % ecc.P
        if y % 2 != header % 2:
            return None
    else:
        if header not in (4, 6, 7) or len(y_bytes) != 32:
            return None
        y = int.from_bytes(y_bytes, 'big')
        if y >= ecc.P or y * y % ecc.P != rhs:
            return None
        if header in (6, 7) and y % 2 != header % 2:
            return None
    return x, y


def decode_raw(raw):
    if len(raw) == 33:
        return decode_envelope(raw[0], raw[1:], None)
    if len(raw) == 65:
        return decode_envelope(raw[0], raw[1:33], raw[33:])
    return None


def point_text(point):
    return 'none' if point is None else f'{point[0]}|{point[1]}'


def uncompressed(point):
    return b'\x04' + point[0].to_bytes(32, 'big') + point[1].to_bytes(32, 'big')


def add_raw(raw):
    point = decode_raw(raw)
    requests.append(f'key {raw.hex()}')
    expected.append(point_text(point))
    raw_cases.append(raw.hex() or '-')
    raw_expected.append('none' if point is None else uncompressed(point).hex())
    counts['raw_decode'] += 1
    counts['raw_valid' if point is not None else 'raw_invalid'] += 1


cases = {b''}
secrets = [1, 2, 3, 7, 11, 17, 123456789, ecc.N - 1]
secrets += [rng.randrange(1, ecc.N) for _ in range(48)]
points = [ecc.mul(secret) for secret in secrets]
for point in points:
    for y in (point[1], ecc.P - point[1]):
        full = uncompressed((point[0], y))
        compressed = bytes([2 + y % 2]) + full[1:33]
        hybrid = bytes([6 + y % 2]) + full[1:]
        cases.update((full, compressed, hybrid,
                      bytes([7 - y % 2]) + full[1:],
                      b'\x04' + full[1:33] + ((y + 1) % ecc.P).to_bytes(32, 'big')))
        for raw in (full, compressed, hybrid):
            cases.add(raw[:-1])
            cases.add(raw + b'\x00')

# Every tag is checked on a valid x and on a valid x/y pair, so malformed
# headers cannot hide behind an independently invalid point.
generator = uncompressed(ecc.G)
for header in range(256):
    cases.add(bytes([header]) + generator[1:33])
    cases.add(bytes([header]) + generator[1:])

boundary_x = list(range(64)) + list(range(ecc.P - 64, ecc.P + 2)) + [(1 << 256) - 1]
for x in boundary_x:
    for header in (2, 3):
        cases.add(bytes([header]) + x.to_bytes(32, 'big'))
    # Invalid out-of-field y must be rejected before modular reduction.
    for y in (0, ecc.P, ecc.P + 1, (1 << 256) - 1):
        cases.add(b'\x04' + x.to_bytes(32, 'big') + y.to_bytes(32, 'big'))

# A valid small x can be represented as x+p within 32 bytes. Its reduction
# would produce a valid point, but the noncanonical coordinate must fail.
for x in range(64):
    point = decode_raw(b'\x02' + x.to_bytes(32, 'big'))
    if point is not None:
        wrapped = x + ecc.P
        cases.add(b'\x02' + wrapped.to_bytes(32, 'big'))
        cases.add(b'\x03' + wrapped.to_bytes(32, 'big'))
        cases.add(b'\x04' + wrapped.to_bytes(32, 'big') + point[1].to_bytes(32, 'big'))

# Derive valid points with small y to test the analogous y+p attack. The
# cube-residue subgroup has order (p-1)/3, coprime to three for this prime.
cube_order = (ecc.P - 1) // 3
cube_inverse = pow(3, -1, cube_order)
small_y_points = []
for y in range(1, 80):
    target = (y * y - 7) % ecc.P
    if pow(target, cube_order, ecc.P) == 1:
        x = pow(target, cube_inverse, ecc.P)
        assert pow(x, 3, ecc.P) == target
        small_y_points.append((x, y))
        cases.add(uncompressed((x, y)))
        cases.add(bytes([6 + y % 2]) + uncompressed((x, y))[1:])
        cases.add(b'\x04' + x.to_bytes(32, 'big') + (ecc.P + y).to_bytes(32, 'big'))
assert small_y_points

for _ in range(192):
    x = rng.randrange(1 << 256)
    cases.add(bytes([2 + rng.randrange(2)]) + x.to_bytes(32, 'big'))
    cases.add(b'\x04' + rng.randbytes(64))
    cases.add(rng.randbytes(rng.randrange(72)))
for length in range(72):
    cases.add((generator + bytes(8))[:length])
for raw in sorted(cases):
    add_raw(raw)

# The PublicKey structure is public, so its direct decoder is also tested on
# malformed constructors that never come from the byte-envelope parser.
for header in (0, 2, 3, 4, 6, 7, 255):
    for x in (b'', generator[1:32], generator[1:33], generator[1:33] + b'\x00'):
        for y in (None, b'', generator[33:-1], generator[33:], generator[33:] + b'\x00'):
            y_arg = '-' if y is None else y.hex()
            requests.append(f'direct {header} {x.hex()} {y_arg}')
            expected.append(point_text(decode_envelope(header, x, y)))
            counts['direct_envelope'] += 1


def core_key(public, secret, want, high_s=False):
    script = push(public) + b'\xac'
    tx = Tx(2, 0)
    tx.inputs.append(Input('11' * 32, 0, 0xfffffffd))
    tx.outputs.append((99_000, b'\x00\x14' + bytes(20)))
    r, s = ecc.sign(secret, tx.bip143_digest(0, script, 100_000))
    tx.inputs[0].witness = [ecc.der(r, ecc.N - s if high_s else s), script]
    spk = b'\x00\x20' + hashlib.sha256(script).digest()
    core_requests.append(f'{spk.hex()} 100000 {tx.serialize().hex()} 0')
    core_expected.append('1' if want else '0')
    counts['core_positive' if want else 'core_negative'] += 1


for secret in (1, 2, 3, 7, 11, 17, 123456789, ecc.N - 1):
    for scalar in (secret, ecc.N - secret):
        point = ecc.mul(scalar)
        full = uncompressed(point)
        for public in (ecc.compress(point), full, bytes([6 + point[1] % 2]) + full[1:]):
            assert decode_raw(public) == point
            core_key(public, scalar, True)
            core_key(public, scalar, True, high_s=True)
    point = ecc.mul(secret)
    full = uncompressed(point)
    invalid = [b'\x05' + full[1:], bytes([7 - point[1] % 2]) + full[1:],
               ecc.compress(point)[:-1], full + b'\x00', b'\x02' + ecc.P.to_bytes(32, 'big'),
               b'\x04' + full[1:33] + ecc.P.to_bytes(32, 'big'), b'\x04' + bytes(64)]
    for public in invalid:
        assert decode_raw(public) is None
        # Sign this exact script, so failure is not explained by signing a
        # different message. The direct parser oracle separately classifies it.
        core_key(public, secret, False)


def affine_add(left, right):
    """Independent affine formulas; no qsb2 multiplication or addition."""
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2:
        if (y1 + y2) % ecc.P == 0:
            return None
        slope = 3 * x1 * x1 * pow(2 * y1, -1, ecc.P) % ecc.P
    else:
        slope = (y2 - y1) * pow((x2 - x1) % ecc.P, -1, ecc.P) % ecc.P
    x3 = (slope * slope - x1 - x2) % ecc.P
    return x3, (slope * (x1 - x3) - y1) % ecc.P


def affine_mul(scalar, point):
    result = None
    while scalar:
        if scalar & 1:
            result = affine_add(result, point)
        point = affine_add(point, point)
        scalar >>= 1
    return result


def verify_scalar(point, message, r, s):
    """The scalar API reduces all three integers modulo n before checking."""
    message, r, s = message % ecc.N, r % ecc.N, s % ecc.N
    if point is None or not r or not s:
        return False
    inverse = pow(s, -1, ecc.N)
    candidate = affine_add(affine_mul(message * inverse % ecc.N, ecc.G),
                           affine_mul(r * inverse % ecc.N, point))
    return candidate is not None and candidate[0] % ecc.N == r


def add_signature_case(category, public, message, r, s, want=None):
    point = None if public is None else decode_raw(public)
    scalar = verify_scalar(point, message, r, s)
    if want is not None:
        assert scalar == want, (category, scalar, want)
    key_argument = '-' if public is None else public.hex()
    requests.append(f'scalar {key_argument} {message} {r} {s}')
    expected.append(f'{str(scalar).lower()}|{str(scalar).lower()}')
    counts['scalar_verify'] += 1
    counts['scalar_positive' if scalar else 'scalar_negative'] += 1
    signature_categories[category] = signature_categories.get(category, 0) + 1
    if public is None:
        return  # Infinity has no serialized public key in the byte API.
    signature = ecc.der(r, s)
    bounded = 0 < r < ecc.N and 0 < s < ecc.N
    accepted = scalar and bounded
    requests.append(f'signature {public.hex()} {message} {signature.hex()}')
    expected.append(str(accepted).lower())
    counts['signature_frontend'] += 1
    counts['frontend_positive' if accepted else 'frontend_negative'] += 1
    # libsecp256k1 expects a 32-byte digest and DER without the hash-type byte.
    assert 0 <= message < 1 << 256
    native_signature_requests.append(
        f'verify {public.hex() or "-"} {message.to_bytes(32, "big").hex()} {signature[:-1].hex()}')
    native_signature_expected.append('1' if accepted else '0')


messages = [0, 1, ecc.N - 1, ecc.N, ecc.N + 1, (1 << 256) - 1,
            int.from_bytes(hashlib.sha256(b'PQSB concrete ECDSA regression').digest(), 'big'), 123456789]
for secret, message in zip((1, 2, 3, 7, 11, 17, 123456789, ecc.N - 1), messages):
    point = ecc.mul(secret)
    full = uncompressed(point)
    public = ecc.compress(point)
    r, s = ecc.sign(secret, message)
    for encoding in (public, full, bytes([6 + point[1] % 2]) + full[1:]):
        add_signature_case('valid_low_s', encoding, message, r, s, True)
        add_signature_case('valid_high_s', encoding, message, r, ecc.N - s, True)
    add_signature_case('wrong_message', public, message ^ 1, r, s, False)
    add_signature_case('wrong_r', public, message, r % (ecc.N - 1) + 1, s, False)
    add_signature_case('wrong_s', public, message, r, s + 1, False)
    # When message=0, negating Q and the verification candidate leaves x
    # unchanged. Use another secret instead of assuming opposite parity fails.
    wrong_public = ecc.compress(ecc.mul(secret % (ecc.N - 1) + 1))
    add_signature_case('wrong_key', wrong_public, message, r, s, False)
    opposite_public = bytes([3 - point[1] % 2]) + public[1:]
    add_signature_case('opposite_y_key', opposite_public, message, r, s, message % ecc.N == 0)
    for invalid_r, invalid_s in ((0, s), (r, 0), (ecc.N, s), (r, ecc.N)):
        add_signature_case('zero_mod_n', public, message, invalid_r, invalid_s, False)
    # These deliberately verify at the scalar API after reduction, while the
    # integer byte frontend and native DER verifier must reject them.
    add_signature_case('r_plus_order', public, message, r + ecc.N, s, True)
    add_signature_case('s_plus_order', public, message, r, s + ecc.N, True)
    cancellation_message = (-r * secret) % ecc.N
    add_signature_case('infinity_candidate', public, cancellation_message, r, s, False)
    add_signature_case('infinity_public_point', None, message, r, s, False)
    add_signature_case('invalid_curve_key', b'\x04' + full[1:33] + bytes(32), message, r, s, False)


# Random signatures almost never exercise reduction of a field x-coordinate
# larger than n. Construct R with x=n+r, then Q=r^-1 R, z=0, and s=1. The
# verification candidate is exactly R, so acceptance requires x mod n.
large_x_cases = 0
for r in range(1, 128):
    candidate = decode_raw(b'\x02' + (ecc.N + r).to_bytes(32, 'big'))
    if candidate is None:
        continue
    point = affine_mul(pow(r, -1, ecc.N), candidate)
    assert point is not None
    assert affine_mul(r, point) == candidate
    for s in (1, ecc.N - 1):
        add_signature_case('candidate_x_above_order', ecc.compress(point), 0, r, s, True)
    large_x_cases += 1
    if large_x_cases == 4:
        break
assert large_x_cases == 4


NATIVE_SOURCE = r'''
#include <stdio.h>
#include <string.h>
#include <secp256k1.h>

static int nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

static int bytes(const char *hex, unsigned char *output, size_t *length, size_t capacity) {
    size_t chars = strcmp(hex, "-") == 0 ? 0 : strlen(hex);
    if (chars % 2 || chars / 2 > capacity) return 0;
    *length = chars / 2;
    for (size_t i = 0; i < *length; ++i) {
        int high = nibble(hex[2 * i]), low = nibble(hex[2 * i + 1]);
        if (high < 0 || low < 0) return 0;
        output[i] = (unsigned char)(16 * high + low);
    }
    return 1;
}

int main(void) {
    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    char line[2048];
    while (fgets(line, sizeof(line), stdin)) {
        if (strncmp(line, "verify ", 7) == 0) {
            char key_hex[1025], message_hex[65], signature_hex[1025], extra[2];
            if (sscanf(line, "verify %1024s %64s %1024s %1s", key_hex, message_hex, signature_hex, extra) != 3) return 6;
            unsigned char key_bytes[512], message[32], signature_bytes[512];
            size_t key_size, message_size, signature_size;
            if (!bytes(key_hex, key_bytes, &key_size, sizeof(key_bytes)) ||
                !bytes(message_hex, message, &message_size, sizeof(message)) ||
                !bytes(signature_hex, signature_bytes, &signature_size, sizeof(signature_bytes)) ||
                message_size != 32) return 7;
            secp256k1_pubkey key;
            secp256k1_ecdsa_signature signature, normalized;
            if (!secp256k1_ec_pubkey_parse(ctx, &key, key_bytes, key_size) ||
                !secp256k1_ecdsa_signature_parse_der(ctx, &signature, signature_bytes, signature_size)) {
                puts("0");
                continue;
            }
            /* Core normalizes high S before the native verifier call. */
            secp256k1_ecdsa_signature_normalize(ctx, &normalized, &signature);
            printf("%d\n", secp256k1_ecdsa_verify(ctx, &normalized, message, &key));
            continue;
        }
        size_t chars = strcspn(line, "\r\n");
        if (chars == 1 && line[0] == '-') chars = 0;
        if (chars % 2 || chars / 2 > 512) return 2;
        unsigned char input[512];
        for (size_t i = 0; i < chars / 2; ++i) {
            int high = nibble(line[2 * i]), low = nibble(line[2 * i + 1]);
            if (high < 0 || low < 0) return 3;
            input[i] = (unsigned char)(16 * high + low);
        }
        secp256k1_pubkey key;
        if (!secp256k1_ec_pubkey_parse(ctx, &key, input, chars / 2)) {
            puts("none");
            continue;
        }
        unsigned char output[65];
        size_t length = sizeof(output);
        if (!secp256k1_ec_pubkey_serialize(ctx, output, &length, &key, SECP256K1_EC_UNCOMPRESSED)) return 4;
        if (length != 65) return 5;
        for (size_t i = 0; i < length; ++i) printf("%02x", output[i]);
        putchar('\n');
    }
    secp256k1_context_destroy(ctx);
    return 0;
}
'''

proc = subprocess.run(['lake', 'env', 'lean', '--run', '../tests/CurveRunner.lean'],
                      cwd=ROOT / 'lean', input='\n'.join(requests) + '\n', text=True,
                      capture_output=True, timeout=600)
assert proc.returncode == 0, proc.stdout + proc.stderr
actual = proc.stdout.splitlines()
assert len(actual) == len(expected), (len(actual), len(expected), proc.stderr)
failures = [(i, requests[i][:180], want, got) for i, (want, got) in enumerate(zip(expected, actual)) if want != got]

# Reuse the already-built pinned dependency and compile only this thin wrapper.
archives = sorted((APP / 'verifier/target/release/build').rglob('libsecp256k1.a'))
assert len(archives) == 1, 'Build exactly one pinned release consensus verifier before this test.'
cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
headers = sorted((cargo_home / 'registry/src').glob(
    '*/bitcoinconsensus-0.106.0+26.0/depend/bitcoin/src/secp256k1/include/secp256k1.h'))
assert len(headers) == 1, 'The pinned bitcoinconsensus registry source must be available.'
with tempfile.TemporaryDirectory(prefix='pqsb-key-parser-') as workspace:
    workspace = Path(workspace)
    source, binary = workspace / 'oracle.c', workspace / 'oracle'
    source.write_text(NATIVE_SOURCE)
    proc = subprocess.run(shlex.split(os.environ.get('CC', 'cc')) +
                          ['-std=c99', '-O2', '-I', str(headers[0].parent), str(source),
                           str(archives[0]), '-o', str(binary)], text=True, capture_output=True, timeout=90)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    proc = subprocess.run([str(binary)], input='\n'.join(raw_cases + native_signature_requests) + '\n', text=True,
                          capture_output=True, timeout=90)
    assert proc.returncode == 0, proc.stdout + proc.stderr
native_results = proc.stdout.splitlines()
assert len(native_results) == len(raw_expected) + len(native_signature_expected)
native_actual = native_results[:len(raw_expected)]
native_signature_actual = native_results[len(raw_expected):]
assert len(native_actual) == len(raw_expected), (len(native_actual), len(raw_expected))
native_failures = [(i, raw_cases[i], want, got) for i, (want, got) in enumerate(zip(raw_expected, native_actual)) if want != got]
native_signature_failures = [(i, native_signature_requests[i], want, got) for i, (want, got) in
                             enumerate(zip(native_signature_expected, native_signature_actual)) if want != got]

verifier = APP / 'verifier/target/release/qsb_verify'
assert verifier.is_file(), 'Build the pinned consensus verifier first.'
proc = subprocess.run([str(verifier)], input='\n'.join(core_requests) + '\n', text=True,
                      capture_output=True, timeout=180)
assert proc.returncode == 0, proc.stdout + proc.stderr
core_actual = proc.stdout.splitlines()
assert len(core_actual) == len(core_expected), (len(core_actual), len(core_expected))
core_failures = [(i, want, got) for i, (want, got) in enumerate(zip(core_expected, core_actual)) if want != got]
print(json.dumps({'counts': counts, 'lean_requests': len(requests), 'native_parser_requests': len(raw_cases),
                  'signature_categories': signature_categories,
                  'native_signature_requests': len(native_signature_requests),
                  'core_requests': len(core_requests),
                  'mismatches': len(failures) + len(native_failures) + len(native_signature_failures) + len(core_failures),
                  'failures': failures[:10], 'native_failures': native_failures[:10], 'core_failures': core_failures[:10],
                  'native_signature_failures': native_signature_failures[:10],
                  'core_flags': 'VERIFY_ALL_PRE_TAPROOT; no relay-policy flags',
                  'scalar_semantics': 'Curve.verify inputs are reduced modulo n; byte frontend rejects out-of-range integers; native verification normalizes high S',
                  'scope': 'Exact key coordinates and concrete ECDSA compared with independent Python arithmetic and pinned native library; separate real ECDSA consensus fixtures; finite regression evidence, not a hash, curve-order, or Core-refinement proof'}, indent=2))
raise SystemExit(bool(failures or native_failures or native_signature_failures or core_failures))
