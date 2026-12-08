"""Check the explicit Borel cocycles for the sharp H-only boundary."""
from itertools import product

for f, poly in [(3, 0b1011), (5, 0b100101)]:
    q = 1 << f

    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return r

    M = [[mul(a, b) for b in range(q)] for a in range(q)]
    sq = [M[a][a] for a in range(q)]
    root = [sq.index(a) for a in range(q)]
    inv = [0] + [next(b for b in range(1, q) if M[a][b] == 1) for a in range(1, q)]

    def tr(a):
        r = a
        for _ in range(1, f):
            a = sq[a]
            r ^= a
        assert r in (0, 1)
        return r

    alpha = next(a for a in range(q) if tr(a) == 1)
    # A coordinates (central bit, x, y). U(s) acts by
    # (t+Tr(s*y^2), x+s*y, y). c and d have values in A^U.
    def d(s):
        return M[alpha][root[s]]

    def c(s, t):
        return M[alpha][root[root[M[s][t]]]]

    # Exact additive cocycle and torus equivariance checks.
    for s, t in product(range(q), repeat=2):
        assert d(s ^ t) == d(s) ^ d(t)
    for s, t, u in product(range(q), repeat=3):
        assert c(s, t) ^ c(s ^ t, u) == c(t, u) ^ c(s, t ^ u)
    for a in range(1, q):
        for s in range(q):
            assert d(M[sq[a]][s]) == M[a][d(s)]
            for t in range(q):
                assert c(M[sq[a]][s], M[sq[a]][t]) == M[a][c(s, t)]
    for s in range(1, q):
        # L_s(t,x,0)=t+Tr(x^2/s) kills the A norm;
        # L_s(0,c(s,s),0)=1, L_s(z+d(s))=0.
        for y in range(q):
            assert tr(M[s][sq[y]]) ^ tr(M[sq[M[s][y]]][inv[s]]) == 0
        assert tr(M[sq[c(s, s)]][inv[s]]) == 1
        assert 1 ^ tr(M[sq[d(s)]][inv[s]]) == 0
    print(f"F{q}: {q*q} additive, {q**3} cocycle, {(q-1)*q*q} torus pair checks; all {q-1} nonzero cyclic obstructions survive")
