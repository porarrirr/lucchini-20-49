"""Exact small controls for the Frattini-central fourth-power lemma.
Not a search for counterexamples over the full crown.
"""
from itertools import product


def mul4(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7  # X^2+X+1
    return r


def det(w):
    a, b, c, d = w
    return mul4(a, d) ^ mul4(b, c)


def add(w, v):
    return tuple(a ^ b for a, b in zip(w, v))


def check_matrix():
    W = list(product(range(4), repeat=4))
    bad = [w for w in W if any(w) and det(w) == 0]
    for w in bad:
        assert {det(add(w, v)) ^ det(w) ^ det(v) for v in W} == set(range(4))
    w, v = (1, 0, 0, 0), (2, 0, 0, 0)
    assert all(any(x) and det(x) == 0 for x in (w, v, add(w, v)))
    print('matrix polar surjectivity:', len(bad), 'nonzero rank-one matrices')


def dihedral(n):
    def m(x, y):
        a, i = x
        b, j = y
        return ((a + (-1 if i else 1) * b) % n, i ^ j)
    def inv(x):
        a, i = x
        return (((1 if i else -1) * a) % n, i)
    def p(x, k):
        r = (0, 0)
        for _ in range(k):
            r = m(r, x)
        return r
    def c(x, y):
        return m(m(m(x, y), inv(x)), inv(y))
    return m, inv, p, c


def check_dihedral():
    # D16, K=<r^2> = C4, quotient C2^2. The bad set here is ONLY
    # the two reflection cosets: not the full matrix rank-one set.
    m, inv, p, c = dihedral(8)
    N = list(product(range(8), range(2)))
    K = [(a, 0) for a in range(0, 8, 2)]
    for x, y in product(N, repeat=2):
        assert p(m(x, y), 4) == m(m(p(x, 4), p(y, 4)), p(c(x, y), 2))
        assert p(m(x, y), 4) == p(m(y, x), 4)
    for k, x in product(K, N):
        assert p(m(k, x), 4) == p(x, 4)
    assert all(p(x, 4) == (0, 0) for x in N if x[1])
    assert p((1, 0), 4) == (4, 0)
    print('D16 controls:', len(N)**2, 'pairs; reflection cosets killed, rotation survives')


def check_automorphism():
    # K=D8 x C2, Phi(K)=<r^2>, Z(K)=<r^2,c>.
    # alpha fixes D8, sends c to c*r^2. Trivial on K/Phi but not Z(K)[2].
    m, inv, p, c = dihedral(4)
    K = list(product(range(4), range(2), range(2)))
    def M(x, y):
        a, i = m(x[:2], y[:2])
        return a, i, x[2] ^ y[2]
    def A(x):
        return (x[0] + 2*x[2]) % 4, x[1], x[2]
    assert all(A(A(x)) == x for x in K)
    assert all(A(M(x,y)) == M(A(x),A(y)) for x,y in product(K, repeat=2))
    assert all(A(x)[1:] == x[1:] and (A(x)[0]-x[0]) % 2 == 0 for x in K)
    assert A((0,0,1)) == (2,0,1)
    print('D8 x C2 automorphism:', len(K)**2, 'pairs; second action hypothesis independent')


if __name__ == '__main__':
    check_matrix()
    check_dihedral()
    check_automorphism()
