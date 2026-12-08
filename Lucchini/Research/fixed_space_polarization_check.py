"""Exact controls for the fixed-space polarization lemma; not a crown-extension search."""
from itertools import product


def field_check(f, polynomial):
    q = 1 << f
    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= polynomial
        return c
    def det(u, v):
        return mul(u[0], v[1]) ^ mul(u[1], v[0])
    def act(h, w):
        a, b, c, d = h
        return (mul(a,w[0]) ^ mul(b,w[1]), mul(c,w[0]) ^ mul(d,w[1]),
                mul(a,w[2]) ^ mul(b,w[3]), mul(c,w[2]) ^ mul(d,w[3]))
    def add(w, v):
        return tuple(a ^ b for a,b in zip(w,v))
    def row(w, v):
        return sum(det(w[2*i:2*i+2], v[2*j:2*j+2]) << (f*(2*i+j))
                   for i,j in product(range(2), repeat=2))
    def rank(rows):
        piv = {}
        for r in rows:
            while r:
                i = r.bit_length()-1
                if i not in piv:
                    piv[i] = r
                    break
                r ^= piv[i]
        return len(piv)
    I = (1,0,0,1)
    H = [h for h in product(range(q),repeat=4) if det(h[:2],h[2:]) == 1]
    trans = [h for h in H if h != I and h[0] == h[3]]
    assert len(H) == q*(q*q-1) and len(trans) == q*q-1
    basis = [tuple((1 << j) if k == i else 0 for k in range(4))
             for i in range(4) for j in range(f)]
    rows = [row(add(act(h,w),w),v)^row(add(act(h,v),v),w)
            for h in trans for w in basis for v in basis]
    # The only constraints are equality of the off-diagonal field functionals.
    expected = [(1 << (f+j)) | (1 << (2*f+j)) for j in range(f)]
    assert rank(rows) == rank(rows+expected) == f
    # Bilinearity reduces vanishing of every diagonal to basis and pair sums.
    diagonal = [row(w,w) for w in basis]
    diagonal += [row(w,v)^row(v,w) for w in basis for v in basis]
    assert rank(rows+diagonal) == f
    assert rank(diagonal) == f
    print(f'GF({q}): {len(rows)} polarization rows, rank {f}, surviving form dimension {3*f}')


def radical_control():
    # Regular permutation module over F2 of any group of even order n,
    # plus its dual, with the invariant alternating evaluation pairing.
    # For SL2(4), n=60. The two independent invariant sums pair to zero.
    n = 60
    allbits = (1 << n)-1
    def b(u,v):
        return ((u[0]&v[1]).bit_count()+(u[1]&v[0]).bit_count())%2
    fixed = [(allbits if a else 0, allbits if c else 0)
             for a,c in product(range(2),repeat=2)]
    assert all(b(u,v)==0 for u,v in product(fixed,repeat=2))
    basis = [(1<<i,0) for i in range(n)]+[(0,1<<i) for i in range(n)]
    assert all(sum(b(u,v) for v in basis)==1 for u in basis)
    print('regular module plus dual: dimension 120, nondegenerate pairing, fixed radical dimension 2')


if __name__ == '__main__':
    for f,p in ((1,3),(2,7),(3,11),(4,19)):
        field_check(f,p)
    radical_control()
    print('PASS: exact polarization and fixed-radical controls; no Lean or extension search')
