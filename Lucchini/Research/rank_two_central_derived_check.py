#!/usr/bin/env python3
"""Finite controls for the rank-two central-derived reduction (not extension enumeration)."""
from itertools import product


def mul4(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return r


def determinant_controls():
    lines = [{0, v} for v in (1, 2, 3)]
    checks = 0
    for u, v in product(range(4), repeat=2):
        L = [0, u, v, u ^ v]
        if not (u or v):
            continue
        for a, b, c, d in product(range(4), repeat=4):
            det = mul4(a, d) ^ mul4(b, c)
            y = L[det]
            if y:
                assert sum(y not in line for line in lines) == 2
                for line in lines:
                    if y not in line:
                        assert len({i for i in range(4) if i in line}) == 2
            checks += 1
    print('determinant/line controls:', checks)


def abelian_norm_controls(mods):
    A = list(product(*(range(m) for m in mods)))
    zero = (0,) * len(mods)

    def add(x, y):
        return tuple((a + b) % m for a, b, m in zip(x, y, mods))

    def scale(x, n):
        return tuple(a * n % m for a, m in zip(x, mods))

    n = 0
    for images in product(*([x for x in A if scale(x, m) == zero] for m in mods)):
        def act(x):
            y = zero
            for a, v in zip(x, images):
                y = add(y, scale(v, a))
            return y

        if not all(act(act(x)) == x for x in A):
            continue
        norms_zero = all(scale(add(x, act(x)), 2) == zero for x in A)
        fixes_doubles = all(act(scale(x, 2)) == scale(x, 2) for x in A)
        assert norms_zero == fixes_doubles
        n += 1
    print('involutory automorphism controls', mods, ':', n)


def central_product_controls(s):
    # D8 * C4 times an elementary abelian group of rank s.
    K = list(product(range(2), range(2), range(4), range(1 << s)))
    one = (0, 0, 0, 0)
    C = (0, 0, 2, 0)

    def mul(x, y):
        a, b, z, e = x
        A, B, Z, E = y
        return a ^ A, b ^ B, (z + Z + 2*b*A) % 4, e ^ E

    def v(x):
        return x[0] + 2*x[1]

    Z = {x for x in K if all(mul(x, y) == mul(y, x) for y in K)}
    assert Z == {x for x in K if not v(x)}
    assert {mul(x, x) for x in K} == {one, C}
    assert {mul(x, x) for x in Z} == {one, C}
    for x, y in product(K, repeat=2):
        xy, yx = mul(x, y), mul(y, x)
        assert xy == yx or xy == mul(yx, C)
    for line in (1, 2, 3):
        A = {x for x in K if v(x) in (0, line)}
        assert len(A) * 2 == len(K)
        assert all(mul(x, y) in A and mul(x, y) == mul(y, x) for x, y in product(A, repeat=2))
        assert {mul(x, x) for x in A} == {one, C}
    print('central product controls:', len(K), 'elements, 3 abelian index-two subgroups')


if __name__ == '__main__':
    determinant_controls()
    for mods in ((4,), (4, 2), (4, 4), (4, 2, 2)):
        abelian_norm_controls(mods)
    for s in range(4):
        central_product_controls(s)
