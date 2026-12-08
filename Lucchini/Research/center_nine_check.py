"""Exact F4 controls for the minimum-center exclusion; not a group search."""
from itertools import product, combinations
from sys import version


def fm(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out


def mv(h, v):
    a, b = v & 3, v >> 2
    return (fm(h[0], a) ^ fm(h[1], b)) | ((fm(h[2], a) ^ fm(h[3], b)) << 2)


H = [h for h in product(range(4), repeat=4)
     if fm(h[0], h[3]) ^ fm(h[1], h[2]) == 1]
I = (1, 0, 0, 1)
P = [(1, t, 0, 1) for t in range(4)]
D = [(a, 0, 0, fm(a, a)) for a in (1, 2, 3)]
T = range(16)
B = (1, 2, 4, 8)
E = list(combinations(range(4), 2))


def form(mask, x, y):
    return sum(((mask >> k) & 1) * (((x >> i) & 1) * ((y >> j) & 1) ^
                                    ((x >> j) & 1) * ((y >> i) & 1))
               for k, (i, j) in enumerate(E)) % 2


def fixed(mask, h):
    return all(form(mask, mv(h, x), mv(h, y)) == form(mask, x, y)
               for x, y in combinations(B, 2))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def tensor(x, y):
    return sum(y << (4*i) for i in range(4) if x >> i & 1)


assert len(H) == 60
pf = [m for m in range(64) if all(fixed(m, h) for h in P)]
assert len(pf) == 8
assert all(fixed(m, h) for m in pf for h in D)
fixed_natural = [v for v in T if all(mv(h, v) == v for h in P)]
assert len(fixed_natural) == 4
assert all(mv(D[1], v) != v for v in fixed_natural if v)
assert all({mv(h, v) for h in H} == set(T)-{0} for v in fixed_natural if v)
print('64 alternating forms: 8 P-fixed, all torus-fixed; natural P-fixed line has no torus-fixed nonzero vector')

involutions = [h for h in H if h != I and all(mv(h, mv(h, v)) == v for v in B)]
assert len(involutions) == 15
# For W=T+T, d(w0,w1)=w0. Subtraction of the BAD norm at w and w+u,
# u in ker d, kills D((1+h)u,d(w)). Check these span all of ker d tensor T.
rows = [tensor(u ^ mv(h, u), v) for h in involutions for u in T for v in T]
assert rank(rows) == 16
print(f'{len(rows)} comparison rows, rank {rank(rows)} of 16; 15 involutions')
print('PASS Python', version.split()[0])
