#!/usr/bin/env python3
"""Exact binary linear constraints on a descended class-three triple map.
Not a finite-group enumeration or a Lean proof.
"""
from itertools import combinations


def mul(a, b, degree, modulus):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << degree):
            a ^= modulus
    return r


def check(degree, modulus):
    q = 1 << degree
    n = 4 * degree
    pairs = list(combinations(range(n), 2))
    pindex = {pair: i for i, pair in enumerate(pairs)}
    tdim = len(pairs) * n
    dim = tdim + degree
    mask = q - 1

    def unpack(x):
        return tuple((x >> (i * degree)) & mask for i in range(4))

    def prod(a, b):
        return mul(a, b, degree, modulus)

    def det(x):
        a, b, c, d = unpack(x)
        return prod(a, d) ^ prod(b, c)

    def t(i, j, k):
        if i == j:
            return 0
        return 1 << (pindex[tuple(sorted((i, j)))] * n + k)

    pivots = {}

    def reduce(row):
        while row:
            k = row.bit_length() - 1
            if k not in pivots:
                return row
            row ^= pivots[k]
        return 0

    def insert(row):
        row = reduce(row)
        if row:
            pivots[row.bit_length() - 1] = row

    jacobi = 0
    for i, j, k in combinations(range(n), 3):
        insert(t(i, j, k) ^ t(j, k, i) ^ t(k, i, j))
        jacobi += 1

    # Rank-one u: T(u,v,u)=ell(det(u+v)+det(u)+det(v)).
    # Since both sides are linear in v it suffices to test basis vectors.
    short = 0
    rank_one = 0
    for u in range(1, 1 << n):
        if det(u):
            continue
        rank_one += 1
        bits = [i for i in range(n) if (u >> i) & 1]
        for j in range(n):
            v = 1 << j
            polar = det(u ^ v) ^ det(u) ^ det(v)
            row = polar << tdim
            for i in bits:
                for k in bits:
                    row ^= t(i, j, k)
            insert(row)
            short += 1

    assert rank_one == (q*q - 1)**2 // (q - 1)
    assert all(reduce(1 << (tdim + i)) == 0 for i in range(degree))
    # The same constraints also force T to vanish, by the geometric proof.
    assert len(pivots) == dim, (q, len(pivots), dim)
    print(f'F_{q}: {rank_one} rank-one vectors; {jacobi + short} equations; rank {len(pivots)}/{dim}; all ell and T coordinates forced zero')


if __name__ == '__main__':
    for d, mod in [(1, 0b11), (2, 0b111), (3, 0b1011), (4, 0b10011)]:
        check(d, mod)
