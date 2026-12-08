"""Finite illustration of class-2 collection, not a proof of 20.49.

P consists of (a_1,...,a_t,z), a_i=(u_i,v_i) in F_p^2 x F_p^2,
with central cocycle sum_{i<j} u_i dot v_j. H=C_p acts by the
unipotent matrix M on u and M^{-T} on v, fixing z. In characteristic
3 the resulting Q=(F_3^4)^3 semidirect C3 has exponent 3.
"""
from itertools import combinations, product
from random import Random
import sys

p, t, m = 3, 3, 3
zero = (0, 0, 0, 0)
identity = ((zero,) * t, 0, 0)

def act(a, h):
    u0, u1, v0, v1 = a
    return ((u0 + h*u1) % p, u1, v0, (v1-h*v0) % p)

def mul(g, k):
    a, z, h = g
    b, w, j = k
    b = tuple(act(v, h) for v in b)
    c = tuple(tuple((u+v) % p for u, v in zip(s, r)) for s, r in zip(a, b))
    cocycle = sum(a[i][0]*b[j][2] + a[i][1]*b[j][3]
                  for i in range(t) for j in range(i+1, t))
    return c, (z+w+cocycle) % p, (h+j) % p

def power(g, n):
    r = identity
    for _ in range(n):
        r = mul(r, g)
    return r

def inverse(g):
    # |G|=3^14, but all element orders divide 9 by the quotient/kernel argument.
    return power(g, 8)

def comm(g, k):
    return mul(mul(mul(g, k), inverse(g)), inverse(k))

subsets = [s for n in range(t+1) for s in combinations(range(t), n)]

def check(a, h):
    x = ((zero,)*t, 0, h)
    y = [(tuple(a[i] if j == i else zero for j in range(t)), 0, 0)
         for i in range(t)]
    F = {}
    for s in subsets:
        g = identity
        for i in s:
            g = mul(g, y[i])
        g = mul(g, x)
        v, z, j = power(g, m)
        assert v == (zero,)*t and j == 0
        F[s] = z
    for s in subsets:
        expected = F[()] + sum(F[(i,)]-F[()] for i in s)
        for i, k in combinations(s, 2):
            c = 0
            for j, l in combinations(range(m), 2):
                left = mul(mul(power(x,j), y[k]), inverse(power(x,j)))
                right = mul(mul(power(x,l), y[i]), inverse(power(x,l)))
                v, z, hh = comm(left,right)
                assert v == (zero,)*t and hh == 0
                c += z
            assert c % p == (F[(i,k)]-F[(i,)]-F[(k,)]+F[()]) % p
            expected += c
        assert F[s] == expected % p
    return F[tuple(range(t))] != 0

if __name__ == '__main__':
    rng = Random(2049)
    vectors = list(product(range(p), repeat=4))
    # Fixed seed, exactly 200 tuples at each of the three h values.
    hits = sum(check(tuple(rng.choice(vectors) for _ in range(t)), h)
               for h in range(p) for _ in range(200))
    assert hits > 0
    print(sys.version.split()[0], '600 tuples; nonzero full powers:', hits,
          '; all subset/commutator identities passed')
