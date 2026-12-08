"""Exact binary ranks for the same-line algebra and determinant factor.
Not a search of group extensions or a Lean proof.
"""
from itertools import product
from sys import version


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return len(pivots)


def check(f, modulus):
    q, n = 1 << f, 2*f
    mask = q-1
    def mul(a,b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1
            a <<= 1
            if a & q: a ^= modulus
        return r
    def sc(a,u):
        return mul(a,u & mask) | (mul(a,u >> f) << f)
    def tensor(u,v):
        return sum(v << (i*n) for i in range(n) if (u >> i) & 1)
    def sym(u,v):
        a,b,c,d = u & mask,u >> f,v & mask,v >> f
        return mul(a,c) | ((mul(a,d)^mul(b,c)) << f) | (mul(b,d) << (2*f))
    def det(u,v):
        return (sym(u,v) >> f) & mask
    basis = [1 << i for i in range(n)]
    rel = [tensor(u,sc(l,v)) ^ tensor(v,sc(l,u))
           for l in range(q) for u,v in product(basis,repeat=2)]
    assert rank(rel) == n*n-3*f
    # The symmetric tensor map annihilates all same-line relations;
    # its image spans all 3f coordinates.
    assert all(sym(u,sc(l,v)) == sym(v,sc(l,u))
               for l in range(q) for u,v in product(basis,repeat=2))
    assert rank(sym(u,v) for u,v in product(basis,repeat=2)) == 3*f
    # Add rank-one diagonal relations: all dependent row pairs.
    diag = [tensor(u,sc(l,u)) for u in range(q*q) for l in range(q)]
    assert rank(rel+diag) == n*n-f
    assert all(det(u,sc(l,u)) == 0 for u in range(q*q) for l in range(q))
    assert rank(det(u,v) for u,v in product(basis,repeat=2)) == f
    # H acts trivially on degree 2: upper and lower elementary generators
    # preserve the cross product, tested on an F2 basis of W x W.
    def cross(w,z):
        return sym(w[0],z[1]) ^ sym(w[1],z[0])
    wb = [(u,0) for u in basis]+[(0,u) for u in basis]
    for l in range(q):
        def upper(w): return w[0]^sc(l,w[1]),w[1]
        def lower(w): return w[0],w[1]^sc(l,w[0])
        for a,b in product(wb,repeat=2):
            assert cross(upper(a),upper(b)) == cross(a,b)
            assert cross(lower(a),lower(b)) == cross(a,b)
    print(f'F{q}: cross tensor {n*n}, same-line rank {rank(rel)}, '
          f'J^2 dimension {3*f}, algebra dimension {1+7*f}, '
          f'determinant quotient dimension {f}')


if __name__ == '__main__':
    for f,p in ((1,3),(2,7),(3,11),(4,19),(5,37)):
        check(f,p)
    print('Python',version.split()[0],'PASS')
