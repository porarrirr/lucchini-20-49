"""Exhaustive scalar cross-form checks over F2 and F4; no GAP or Lean claims."""
import sys


def mul(a, b, d, poly):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & (1 << d):
            a ^= poly
    return out


def check(d, poly):
    q = 1 << d
    n = 2 * d
    mask = q - 1
    def scale(a, lam):
        return mul(a & mask, lam, d, poly) | (mul(a >> d, lam, d, poly) << d)
    def tensor(a, b):
        return sum((b << (n * i)) for i in range(n) if a >> i & 1)
    constraints = {tensor(a, scale(a, lam)) for a in range(q*q) for lam in range(q)} - {0}
    allowed = [c for c in range(1 << (n*n)) if all((c & z).bit_count() % 2 == 0 for z in constraints)]
    assert len(allowed) == q
    for c in allowed:
        def value(a, b):
            return (c & tensor(a, b)).bit_count() % 2
        def det(a,b):
            return mul(a & mask, b >> d,d,poly) ^ mul(a >> d,b & mask,d,poly)
        def lin(z):
            return value(1, z << d)
        assert all(value(a,b) == lin(det(a,b)) for a in range(q*q) for b in range(q*q))
        if c:
            assert all({value(a,b) for b in range(q*q)} == {0,1} for a in range(1,q*q))
    print(f'F_{q}: {1 << (n*n)} scalar bilinear forms; {len(allowed)} balanced alternating forms, all determinant factorizations verified')


if __name__ == '__main__':
    print(sys.version.split()[0])
    check(1, 0b11)
    check(2, 0b111)
