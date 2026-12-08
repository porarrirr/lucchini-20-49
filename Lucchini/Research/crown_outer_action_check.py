"""Arithmetic sanity checks for periodic class-two collection, not a group search."""
from itertools import product
from math import comb, prod
from random import Random
import sys


def triangular(a, b, n, p):
    L = len(a)
    return sum(a[j % L] * b[k % L]
               for k in range(n * L) for j in range(k)) % p


def check(a, b, n, p):
    L = len(a)
    inside = sum(a[j] * b[k] for k in range(L) for j in range(k))
    rhs = (n * inside + comb(n, 2) * sum(a) * sum(b)) % p
    lhs = triangular(a, b, n, p)
    assert lhs == rhs, (p, a, b, n, lhs, rhs)
    if n % p == 0 and comb(n, 2) % p == 0:
        assert lhs == 0
    if n % p == 0 and (sum(a) % p == 0 or sum(b) % p == 0):
        assert lhs == 0
    return lhs


if __name__ == '__main__':
    count = 0
    for p, L in [(2, 1), (2, 2), (2, 4), (3, 1), (3, 3)]:
        vectors = list(product(range(p), repeat=L))
        for a, b in product(vectors, repeat=2):
            for n in (1, p, p*p):
                check(a, b, n, p)
                count += 1
    rng = Random(20261208)
    for p, L in [(2, 8), (3, 9), (5, 5)]:
        for _ in range(50):
            a = [rng.randrange(p) for _ in range(L)]
            b = [rng.randrange(p) for _ in range(L)]
            for n in (1, p, p*p):
                check(a, b, n, p)
                count += 1
    # The n=2, p=2 exception is genuine for the arithmetic identity alone.
    assert check([1], [1], 2, 2) == 1
    sizes = [prod(2**d - 2**i for i in range(d)) for d in range(1, 5)]
    assert all(x % 5 for x in sizes[:3]) and sizes[3] % 5 == 0
    print(f'Python {sys.version.split()[0]}; periodic checks={count}; GL_d(2) orders={sizes}')
