"""Rank-one square coverage and quadratic determinant factor, exact F2 ranks."""
from itertools import product


def check_field(f, modulus):
    q = 1 << f
    def mul(a,b):
        c=0
        while b:
            if b&1: c ^= a
            b >>= 1
            a <<= 1
            if a&q: a ^= modulus
        return c
    vec=list(product(range(q),repeat=2))
    nonzero=vec[1:]
    def dot(u,v): return mul(u[0],v[0])^mul(u[1],v[1])
    def outer(u,v): return tuple(mul(a,b) for a in u for b in v)
    def matrixmul(a,b):
        return (mul(a[0],b[0])^mul(a[1],b[2]),mul(a[0],b[1])^mul(a[1],b[3]),
                mul(a[2],b[0])^mul(a[3],b[2]),mul(a[2],b[1])^mul(a[3],b[3]))
    def det(w): return mul(w[0],w[3])^mul(w[1],w[2])
    n=4*f
    def row(w):
        z=sum(a<<(f*i) for i,a in enumerate(w))
        out=z; bit=n
        for i in range(n):
            for j in range(i+1,n):
                out |= (((z>>i)&(z>>j)&1)<<bit)
                bit += 1
        return out
    bad=set()
    for u in nonzero:
        ell=(u[1],u[0]); U=outer(u,ell)
        assert matrixmul(U,U)==(0,0,0,0)
        h=(U[0]^1,U[1],U[2],U[3]^1)
        assert det(h)==1 and h!=(1,0,0,1)
        x=next(v for v in vec if dot(ell,v)==1)
        for v in nonzero:
            w=outer(u,v)
            assert matrixmul(U,outer(x,v))==w and det(w)==0
            bad.add(w)
    assert len(bad)==(q*q-1)**2//(q-1)
    pivots={}
    for w in sorted(bad):
        r=row(w)
        while r:
            i=r.bit_length()-1
            if i not in pivots:
                pivots[i]=r
                break
            r ^= pivots[i]
    dim=n*(n+1)//2
    assert dim-len(pivots)==f
    # The f coordinate functions of det are independent quadratic solutions:
    # det(diag(1,2^i)) runs through the F2 basis of the field.
    assert all(det((1,0,0,1<<i))==1<<i for i in range(f))
    print(f'F_{q}: {len(bad)} rank-one matrices, {dim} quadratic coefficients, rank {len(pivots)}')


if __name__=='__main__':
    for f,p in ((1,0b11),(2,0b111),(3,0b1011),(4,0b10011)):
        check_field(f,p)
    print('PASS: square coverage and quadratic solution dimension')
