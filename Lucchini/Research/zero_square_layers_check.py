"""Finite checks for the zero-square layer argument; not a group search."""
from itertools import product


def mul(a, b):
    c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return c ^ 7 if c & 4 else c


def det(u, v):
    return mul(u & 3, v >> 2) ^ mul(u >> 2, v & 3)


def row(u, v):
    return sum(((u >> i) & (v >> j) & 1) << (4*i+j)
               for i in range(4) for j in range(4))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()-1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def determinant_check():
    bad = [row(u, v) for u, v in product(range(16), repeat=2) if det(u,v)==0]
    assert len(bad) == 76 and rank(bad) == 14
    masks = [sum(((det(1<<i, 1<<j)>>k)&1) << (4*i+j)
                 for i in range(4) for j in range(4)) for k in range(2)]
    assert rank(masks)==2
    for u,v in product(range(16),repeat=2):
        assert sum(((row(u,v)&m).bit_count()%2)<<k for k,m in enumerate(masks)) == det(u,v)
    print('rank-deficient bilinear constraints: 76 rows, rank 14, determinant basis verified')


def block_check(r,s):
    # All block matrices acting trivially on 2M and M[2]/2M.
    # Test bijectivity in small dimensions, without assuming the formula.
    points = list(product(*([range(4)]*r+[range(2)]*s)))
    n=0
    for bits in product(range(2),repeat=r*r+2*r*s):
        aa=bits[:r*r]; bb=bits[r*r:r*r+r*s]; cc=bits[r*r+r*s:]
        def f(x):
            return tuple((x[i]+2*sum(aa[i*r+j]*x[j] for j in range(r))
                          +2*sum(bb[i*s+j]*x[r+j] for j in range(s)))%4 for i in range(r))+tuple(
                (x[r+i]+sum(cc[i*r+j]*x[j] for j in range(r)))%2 for i in range(s))
        assert len({f(x) for x in points})==len(points)
        n+=1
    assert n==2**(r*r+2*r*s)
    print(f'block kernel r={r}, s={s}: {n} bijections')


if __name__ == '__main__':
    determinant_check()
    for r,s in [(1,0),(1,1),(1,2),(2,1),(2,2)]:
        block_check(r,s)
    for n in range(4):
        order=1
        for j in range(n): order*=2**n-2**j
        assert order%5!=0
    print('GL_n(2), n<=3: no factor 5')
