"""secp256k1 and ECDSA, as Bitcoin uses them. Plain Python: correct and slow, for keys and witnesses, not for search."""
import hashlib
import hmac

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141     # the group order, q in the formulas
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INF = None


def inv(a, m=N):
    return pow(a % m, -1, m)


def add(p1, p2):
    if p1 is INF: return p2
    if p2 is INF: return p1
    (x1, y1), (x2, y2) = p1, p2
    if x1 == x2:
        if (y1 + y2) % P == 0: return INF
        lam = 3 * x1 * x1 * inv(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def neg(pt):
    return INF if pt is INF else (pt[0], (-pt[1]) % P)


def mul(k, pt=G):
    k %= N
    out, add_ = INF, pt
    while k:
        if k & 1: out = add(out, add_)
        add_ = add(add_, add_)
        k >>= 1
    return out


def lift_x(x, odd=False):
    """The point with x-coordinate x and the given parity of y, or None."""
    if not 0 <= x < P: return None
    ysq = (pow(x, 3, P) + 7) % P
    y = pow(ysq, (P + 1) // 4, P)
    if y * y % P != ysq: return None
    return (x, y if (y & 1) == odd else P - y)


def compress(pt):
    return bytes([2 + (pt[1] & 1)]) + pt[0].to_bytes(32, 'big')


def decompress(b):
    if len(b) == 33 and b[0] in (2, 3):
        return lift_x(int.from_bytes(b[1:], 'big'), b[0] == 3)
    if len(b) == 65 and b[0] == 4:
        pt = (int.from_bytes(b[1:33], 'big'), int.from_bytes(b[33:], 'big'))
        return pt if (pt[1] ** 2 - pt[0] ** 3 - 7) % P == 0 else None
    return None


def verify(pub, z, r, s):
    """ECDSA as Bitcoin Core checks it, after the signature's second number is brought to the low half."""
    if pub is INF or not (1 <= r < N and 1 <= s < N): return False
    w = inv(s)
    pt = add(mul(z * w), mul(r * w, pub))
    return pt is not INF and pt[0] % N == r


def _rfc6979(key, z):
    x, h = key.to_bytes(32, 'big'), (z % N).to_bytes(32, 'big')
    v, k = b'\x01' * 32, b'\x00' * 32
    k = hmac.new(k, v + b'\x00' + x + h, hashlib.sha256).digest(); v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v + b'\x01' + x + h, hashlib.sha256).digest(); v = hmac.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        n = int.from_bytes(v, 'big')
        if 1 <= n < N: return n
        k = hmac.new(k, v + b'\x00', hashlib.sha256).digest(); v = hmac.new(k, v, hashlib.sha256).digest()


def sign(key, z):
    """ECDSA with the nonce of RFC 6979 and a low second number."""
    k = _rfc6979(key, z)
    r = mul(k)[0] % N
    s = inv(k) * (z + r * key) % N
    assert r and s
    return r, min(s, N - s)


def der_int(v):
    b = v.to_bytes((v.bit_length() + 7) // 8 or 1, 'big')
    return b'\x00' + b if b[0] & 0x80 else b


def der(r, s, hashtype=1):
    """A signature in strict DER, with its hash-type byte."""
    a, b = der_int(r), der_int(s)
    body = b'\x02' + bytes([len(a)]) + a + b'\x02' + bytes([len(b)]) + b
    return b'\x30' + bytes([len(body)]) + body + bytes([hashtype])


def parse_der(sig):
    """(r, s, hashtype) of a signature with its type byte, or None if it is not strict DER."""
    try:
        if sig[0] != 0x30 or sig[1] != len(sig) - 3 or sig[2] != 2: return None
        lr = sig[3]; r = sig[4:4 + lr]
        if sig[4 + lr] != 2: return None
        ls = sig[5 + lr]; s = sig[6 + lr:6 + lr + ls]
        if 6 + lr + ls != len(sig) - 1: return None
        for x in (r, s):
            if not x or x[0] & 0x80 or (len(x) > 1 and x[0] == 0 and not x[1] & 0x80): return None
        return int.from_bytes(r, 'big'), int.from_bytes(s, 'big'), sig[-1]
    except IndexError:
        return None


def der_len(v):
    """Bytes of a positive number in a signature."""
    return len(der_int(v))
