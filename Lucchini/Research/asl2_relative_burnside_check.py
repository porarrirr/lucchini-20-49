"""Exact checks of the finite quotient Q; not a search of its extensions."""
from collections import Counter
from itertools import product
from math import lcm


def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7  # X^2 + X + 1
    return z


def dot(a, b, c, d):
    return mul(a, b) ^ mul(c, d)


def mm(h, j):
    a, b, c, d = h
    e, f, g, k = j
    return (dot(a, e, b, g), dot(a, f, b, k),
            dot(c, e, d, g), dot(c, f, d, k))


def act(h, w):
    return mm(h, w)  # columns of w are the two vectors


I = (1, 0, 0, 1)
Z = (0, 0, 0, 0)
MATS = list(product(range(4), repeat=4))


def det(w):
    a, b, c, d = w
    return dot(a, d, b, c)


H = [h for h in MATS if det(h) == 1]


def qm(x, y):
    w, h = x
    v, j = y
    return tuple(a ^ b for a, b in zip(w, act(h, v))), mm(h, j)


def order(x):
    y = (Z, I)
    for n in range(1, 61):
        y = qm(y, x)
        if y == (Z, I):
            return n
    raise AssertionError(x)


def closure(gens):
    seen = {(Z, I)}
    queue = [(Z, I)]
    for x in queue:
        for y in gens:
            z = qm(x, y)
            if z not in seen:
                seen.add(z)
                queue.append(z)
    return seen


def main():
    counts = Counter()
    for h in H:
        for w in MATS:
            n = order((w, h))
            kind = ('good' if h == I and det(w) else
                    'bad' if n in (1, 2, 4) else 'odd')
            counts[kind, n] += 1
    assert len(H) == 60
    assert sum(counts.values()) == 15360
    assert lcm(*(n for _, n in counts)) == 60
    assert counts['good', 2] == 180
    assert sum(v for (k, _), v in counts.items() if k == 'bad') == 3916
    assert counts['bad', 4] == 3600
    h3 = next(h for h in H if order((Z, h)) == 3)
    h5 = next(h for h in H if order((Z, h)) == 5)
    assert len(closure([(Z, h3), (Z, h5)])) == 60
    assert len(closure([(I, I), (Z, h3), (Z, h5)])) == 15360
    print('Q order=15360, exponent=60')
    print('fixed generators:', (I, I), (Z, h3), (Z, h5))
    print('counts:', sorted(counts.items()))
    print('quotient checks passed; no extension or Lean check performed')


if __name__ == '__main__':
    main()
