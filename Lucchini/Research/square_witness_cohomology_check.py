#!/usr/bin/env python3
"""Exact F2 cocycle calculations for SL2(F4); not a search for extensions."""
from itertools import product


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out


def matmul(g, h):
    a, b, c, d = g
    e, f, k, l = h
    return (mul(a, e) ^ mul(b, k), mul(a, f) ^ mul(b, l),
            mul(c, e) ^ mul(d, k), mul(c, f) ^ mul(d, l))


I = (1, 0, 0, 1)
H = [g for g in product(range(4), repeat=4)
     if mul(g[0], g[3]) ^ mul(g[1], g[2]) == 1]
idx = {g: i for i, g in enumerate(H)}
assert len(H) == 60
multab = [[idx[matmul(g, h)] for h in H] for g in H]
ident = idx[I]


def apply(g, v):
    a, b, c, d = g
    x, y = v & 3, v >> 2
    return (mul(a, x) ^ mul(b, y)) | ((mul(c, x) ^ mul(d, y)) << 2)


def order(g):
    t, n = g, 1
    while t != ident:
        t = multab[t][g]
        n += 1
    return n


a, b = next((a, b) for a in range(60) if order(a) == 2
            for b in range(60) if order(b) == 3 and order(multab[a][b]) == 5)
seen, stack = {ident}, [ident]
while stack:
    g = stack.pop()
    for h in (a, b):
        k = multab[g][h]
        if k not in seen:
            seen.add(k)
            stack.append(k)
assert len(seen) == 60


def rank(rows):
    basis = {}
    for r in rows:
        while r:
            p = r.bit_length() - 1
            if p in basis:
                r ^= basis[p]
            else:
                basis[p] = r
                break
    return len(basis)

def line(v):
    x, y = v & 3, v >> 2
    return next(i for i, z in enumerate([1, 4, 5, 9, 13])
                if v in {mul(c, z & 3) | (mul(c, z >> 2) << 2)
                         for c in (1, 2, 3)})


reps = [1, 4, 5, 9, 13]
perms = [[line(apply(g, v)) for v in reps] for g in H]
assert all(sorted(p) == list(range(5)) for p in perms)


def deleted_cols(p):
    # Even-weight submodule of the 5-point permutation module. Basis e_i+e_4.
    return [((1 << p[i]) ^ (1 << p[4])) & 15 for i in range(4)]


def lin(cols, x):
    y = 0
    for i, c in enumerate(cols):
        if x >> i & 1:
            y ^= c
    return y


def cohomology(name, acts, d):
    # All cocycle equations for all 60^2 group element pairs, no presentation assumption.
    assert all(lin(acts[g], acts[h][j]) == acts[multab[g][h]][j]
               for g in range(60) for h in range(60) for j in range(d))
    def equations():
        for g in range(60):
            for h in range(60):
                gh = multab[g][h]
                for i in range(d):
                    r = (1 << (gh*d+i)) ^ (1 << (g*d+i))
                    for j in range(d):
                        if acts[g][j] >> i & 1:
                            r ^= 1 << (h*d+j)
                    yield r
    z = 60*d-rank(equations())
    bdim = rank(sum((acts[g][j] ^ (1 << j)) << (g*d) for g in range(60))
                 for j in range(d))
    # Independent triangle-relator check: cocycles are determined by two values.
    def relation_cols(word):
        out = []
        for j in range(2*d):
            u, v = (1 << j, 0) if j < d else (0, 1 << (j-d))
            val, g = 0, ident
            for k in word:
                val ^= lin(acts[g], u if k == a else v)
                g = multab[g][k]
            assert g == ident
            out.append(val)
        return [sum(((out[j] >> i) & 1) << j for j in range(2*d))
                for i in range(d)]
    z2 = 2*d-rank(relation_cols([a]*2) + relation_cols([b]*3) +
                  relation_cols([a,b]*5))
    assert z2 == z
    print(f'{name}: dim Z^1={z}, dim B^1={bdim}, dim H^1={z-bdim}')
    return z-bdim


assert cohomology('trivial', [[1] for _ in H], 1) == 0
assert cohomology('natural (F4^2 over F2)', [[apply(g, 1 << i) for i in range(4)]
                                            for g in H], 4) == 2
assert cohomology('deleted 5-point permutation', [deleted_cols(p) for p in perms], 4) == 0

# D16 is a sharpness control for the class-three collection: r^8=s^2=1,
# s r s=r^-1. Its center is <r^4> and quotient by that center has class two.
def dm(g, h):
    a, b = g
    c, d = h
    return ((a + (-c if b else c)) % 8, b ^ d)


def di(g):
    a, b = g
    return ((a if b else -a) % 8, b)


def dc(g, h):
    return dm(dm(dm(g,h),di(g)),di(h))


def sq(g):
    return dm(g,g)


D16 = list(product(range(8), range(2)))
for g,h,k in product(D16, repeat=3):
    assert sq(dc(dm(g,h),k)) == dm(sq(dc(g,k)),sq(dc(h,k)))
    assert sq(dc(g,dm(h,k))) == dm(sq(dc(g,h)),sq(dc(g,k)))
assert sq(dc((0,1),(1,1))) == (4,0)
print('D16: 8192 commutator-square bilinearity checks passed; nonzero square control')
