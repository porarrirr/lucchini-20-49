"""Exact unitriangular tests for nilpotent-kernel support interpolation."""
from itertools import product
from random import Random


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mul(a, b, p):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) % p
                       for j in range(n)) for i in range(n))


def powr(a, e, p):
    r = eye(len(a))
    while e:
        if e & 1:
            r = mul(r, a, p)
        a = mul(a, a, p)
        e >>= 1
    return r


def trans(n, i, j):
    a = [list(row) for row in eye(n)]
    a[i][j] = 1
    return tuple(map(tuple, a))


def prod(xs, n, p):
    r = eye(n)
    for x in xs:
        r = mul(r, x, p)
    return r


def boundary(p, m):
    # m is a positive power of p. K omits the last adjacent entry;
    # all of K has m-th power one and class m-1.
    n = m + 1
    s = [trans(n, i, i + 1) for i in range(m - 1)]
    s += [trans(n, m - 2, m)]
    t = trans(n, m - 1, m)
    count = 0
    for l in range(m - 1):
        for word in product(s, repeat=l):
            assert powr(prod((*word, t), n, p), m, p) == eye(n)
            count += 1
    w = prod((*s[:m - 1], t), n, p)
    assert powr(w, m, p) == trans(n, 0, m)
    assert powr(w, m*p, p) == eye(n)
    return count


def random_ut(n, p, rng):
    return tuple(tuple(int(i == j) if i >= j else rng.randrange(p)
                       for j in range(n)) for i in range(n))


def check_support(p, n, m, size, trials):
    # Evaluate the universal deletion-factor identity in UT_n(F_p),
    # allowing independently assigned y_{i,j}, not only automorphism orbits.
    rng = Random(12345 + p + n + m + size)
    exp = 1
    while exp < n:
        exp *= p
    masks = sorted(range(1 << size), key=lambda u: (u.bit_count(), u))
    high = 0
    for _ in range(trials):
        y = [[random_ut(n, p, rng) for i in range(size)] for j in range(m)]
        factors = {}
        for u in masks:
            f = prod((y[j][i] for j in range(m) for i in range(size)
                      if u >> i & 1), n, p)
            pref = prod((factors[v] for v in masks if v != u and v & u == v), n, p)
            factors[u] = mul(powr(pref, exp - 1, p), f, p)
            if u.bit_count() >= n:
                assert factors[u] == eye(n)
                high += 1
    return high


if __name__ == '__main__':
    for p, m in [(2, 2), (3, 3), (2, 4), (5, 5)]:
        print(f'boundary p={p}, m={m}: {boundary(p, m)} short words, long witness survives')
    total = sum(check_support(p, n, m, size, 8)
                for p, n, m, size in [(2, 4, 4, 5), (3, 4, 3, 5), (2, 5, 4, 6)])
    print(f'{total} high-support factors checked; all trivial')
