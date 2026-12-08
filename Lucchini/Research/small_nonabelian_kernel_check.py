#!/usr/bin/env python3
"""Exact controls for the noncyclic-center residual; not a group-library search."""
from itertools import product
from math import prod
from sys import version


def fm(a, b):
    x = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return x ^ (7 if x & 4 else 0)


def tr(a):
    return a ^ fm(a, a)


def det(u, v):
    return fm(u & 3, v >> 2) ^ fm(u >> 2, v & 3)


def scale(a, u):
    return fm(a, u & 3) | (fm(a, u >> 2) << 2)


def mv(h, u):
    a, b, c, d = h
    x, y = u & 3, u >> 2
    return (fm(a, x) ^ fm(b, y)) | ((fm(c, x) ^ fm(d, y)) << 2)


def pairing(u, v):
    return tr(det(u, v))


def check_geometry():
    H = [h for h in product(range(4), repeat=4)
         if fm(h[0], h[3]) ^ fm(h[1], h[2]) == 1]
    assert len(H) == 60
    I = (1, 0, 0, 1)
    invols = [h for h in H if h != I and all(mv(h, mv(h, u)) == u for u in range(16))]
    assert len(invols) == 15
    assert all(any(pairing(u, v) for v in range(16)) for u in range(1, 16))
    assert all(pairing(mv(h, u), mv(h, v)) == pairing(u, v)
               for h in H for u in range(16) for v in range(16))
    # The norm constraint is checked for every coefficient/offset and each
    # transvection, using a fixed u outside its fixed line.  Vary all v.
    tests = survivors = 0
    for h in invols:
        u = next(u for u in range(16) if mv(h, u) != u)
        a = mv(h, u) ^ u
        for c, d, offset in product(range(4), range(4), range(16)):
            vals = [pairing(a, scale(c, u) ^ scale(d, v) ^ offset) for v in range(16)]
            tests += len(vals)
            if not any(vals):
                assert d == 0
                survivors += 1
    assert tests == 61440 and survivors == 480
    print(f'geometry: {tests} exact values, {survivors} surviving triples, all d=0')
    return [I] + invols


def check_bilinear():
    # Every H-invariant scalar bilinear form on W x W is represented by
    # four trace-determinant coefficients.  A single transvection's
    # polarized norm equation forces the mixed coefficients to agree.
    h = (1, 1, 0, 1)
    basis = [1 << i for i in range(8)]
    def N(w):
        u, v = w & 15, w >> 4
        return (u ^ mv(h, u)) | ((v ^ mv(h, v)) << 4)
    survivors = 0
    for a, b, c, d in product(range(4), repeat=4):
        def F(w, v):
            u1, u2 = w & 15, w >> 4
            v1, v2 = v & 15, v >> 4
            return tr(fm(a, det(u1, v1)) ^ fm(b, det(u1, v2)) ^
                      fm(c, det(u2, v1)) ^ fm(d, det(u2, v2)))
        if all(F(N(w), v) == F(N(v), w) for w in basis for v in basis):
            survivors += 1
            assert b == c and all(F(w, w) == 0 for w in range(256))
    assert survivors == 64
    print('bilinear: 256 invariant forms, 64 polarized survivors, all alternating')


# A concrete K=E8 x C2^4, coordinates t (two bits modulo the center)
# and z (one central commutator bit plus four other central bits).
# The cocycle gives D8 for minus=False and Q8 for minus=True.
def kmul(a, b, minus):
    t, z = a; u, r = b
    cocycle = (t >> 1) * (u & 1)
    if minus:
        cocycle ^= ((t & 1) * (u & 1)) ^ ((t >> 1) * (u >> 1))
    return t ^ u, z ^ r ^ (cocycle & 1)


def check_norm(invols):
    count = 0
    for h in invols:
        for u in range(16):
            # B on Z for the Q-action (u,v,h); v is irrelevant here.
            def B(z):
                v = mv(h, z >> 1)
                return (v << 1) | ((z & 1) ^ pairing(u, v))
            for delta in range(32):
                # If alpha(k)=k*delta, its iterates use B on delta.
                shifts = [0, delta, delta ^ B(delta), delta ^ B(delta) ^ B(B(delta))]
                predicted = delta ^ B(B(delta))
                for t, minus in product(range(1, 4), (False, True)):
                    k = (t, 0)
                    total = (0, 0)
                    for shift in shifts:
                        total = kmul(total, kmul(k, (0, shift), minus), minus)
                    assert total == (0, predicted)
                    assert predicted == pairing(u ^ mv(h, u), delta >> 1)
                    count += 1
    assert count == 49152
    print(f'norm: {count} exact products in D8 x C2^4 and Q8 x C2^4')


def main():
    assert all(prod((2**d-2**i) for i in range(d)) % 5 for d in range(1, 4))
    check_norm(check_geometry())
    check_bilinear()
    print('Python', version.split()[0], 'PASS')

if __name__ == '__main__':
    main()
