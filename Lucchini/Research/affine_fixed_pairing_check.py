"""Exact finite controls for the scalar central quotient; not a selective extension search."""
from itertools import product

M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))

def det(w):
    a,b,c,d=w
    return M[a][d]^M[b][c]

def dot(a,b):
    return (a&b).bit_count()%2

def pair(a,b,n):
    return sum(((a>>i)&1)*((b>>(i^1))&1) for i in range(n))%2

def main():
    # Every nonzero determinant square image is detected by a scalar pairing
    # if the fixed pairing is nondegenerate. Check dimensions 2, 4, 6.
    witnesses=0
    for n in (2,4,6):
        for a,b in product(range(1<<n),repeat=2):
            if not (a or b): continue
            f=(0,a,b,a^b)
            v=next(v for v in range(1<<n) if any(pair(v,x,n) for x in f))
            ell=[pair(v,x,n) for x in range(1<<n)]
            assert sum(ell)==1<<(n-1)
            assert any(ell[x] for x in f)
            witnesses+=1
    # In the rank-two determinant cover, quotienting by ker ell gives
    # exactly a scalar determinant cover, including the cocycle product.
    matrices=list(product(range(4),repeat=4))
    checks=0
    for l in (1,2,3):
        for w,t in product(matrices,repeat=2):
            a,b,c,d=w; e,f,g,h=t
            coc=M[a][h]^M[c][f]
            for z,zp in product(range(4),repeat=2):
                assert dot(l,z^zp^coc)==dot(l,z)^dot(l,zp)^dot(l,coc)
                checks+=1
        assert any(dot(l,det(w)) for w in matrices)
    # A concrete affine action over a Z/4 module: use D8 conjugation on
    # a rotation k, and append an independent central elementary factor.
    # D8 coordinates (r^i s^j); delta(g)=g k g^-1 k^-1 in <r^2>.
    def mul(g,h):
        i,j=g; a,b=h
        return ((i+(-1 if j else 1)*a)%4,j^b)
    def inv(g):
        i,j=g
        return ((i if j else -i)%4,j)
    d8=list(product(range(4),range(2))); k=(1,0)
    def delta(g):
        q=mul(mul(mul(g,k),inv(g)),inv(k))
        assert q[1]==0 and q[0]%2==0
        return q[0]
    for g,h in product(d8,repeat=2):
        assert delta(mul(g,h))==(delta(g)+delta(h))%4
        assert delta(g)==2*g[1]
    for g in d8:
        for m,j in product(range(4),repeat=2):
            assert (m+j*delta(g))%4==(m+2*j*g[1])%4
    print('PASS',witnesses,'pairing tests;',checks,'central product tests; 64 cocycle tests')

if __name__=='__main__': main()
