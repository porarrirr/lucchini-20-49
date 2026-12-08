"""Exact regression checks for the central commutator mixed-norm lemma.
Not an enumeration of extensions over the crown."""
from itertools import product

def extraspecial(n, minus=False):
    N=1<<(2*n); d=2*n
    def cocycle(v,w):
        b=sum(((v>>(2*i+1))&1)*((w>>(2*i))&1) for i in range(n))
        if minus: b+=(v&w&3).bit_count()
        return b&1
    def mul(a,b):
        v,z=a>>1,a&1; w,t=b>>1,b&1
        return ((v^w)<<1)|(z^t^cocycle(v,w))
    def Q(v):return cocycle(v,v)
    def B(v,w):return cocycle(v,w)^cocycle(w,v)
    candidates=[[v for v in range(1,N) if Q(v)==Q(1<<i)] for i in range(d)]
    count=order4=norm_zero=0
    for images in product(*candidates):
        if any(B(images[i],images[j])!=B(1<<i,1<<j) for i in range(d) for j in range(i)):continue
        # Preserving the nondegenerate Gram matrix implies independence.
        for bits in range(1<<d):
            A=[]
            for k in range(2*N):
                v,z=k>>1,k&1; r=z
                for i in range(d):
                    if v>>i&1:r=mul(r,(images[i]<<1)|(bits>>i&1))
                A.append(r)
            assert len(set(A))==2*N
            if any(A[A[A[A[k]]]]!=k for k in range(2*N)):continue
            count+=1
            nontrivial=any(A[A[k]]>>1!=k>>1 for k in range(2*N))
            order4+=nontrivial
            def F(k):return mul(mul(k,A[k]),mul(A[A[k]],A[A[A[k]]]))
            if all(F(k)==0 for k in range(2*N)):
                norm_zero+=1
                assert not nontrivial
            # The actual mixed commutator product, expressed on V.
            # D=1 for all v,u iff A^2 acts trivially on V.
            assert (not nontrivial)==all(B(v,(A[A[u<<1]]>>1)^u)==0 for v in range(N) for u in range(N))
    print('extraspecial',n,minus,'automorphisms of order dividing 4',count,'outer order 4',order4,'all norm products trivial',norm_zero)

# Field multiplication for GF(2^f), polynomial encoded by bits.
def field_check(f,poly):
    q=1<<f
    def fm(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return c
    def mat(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[j+2]) for i in range(2) for j in range(2))
    I=(1,0,0,1);O=(0,0,0,0)
    def add(a,b):return tuple(x^y for x,y in zip(a,b))
    W=list(product(range(q),repeat=4))
    H=[h for h in W if fm(h[0],h[3])^fm(h[1],h[2])==1]
    invs=[h for h in H if h!=I and mat(h,h)==I]
    singular={w for w in W if fm(w[0],w[3])==fm(w[1],w[2])}
    squares={add(u,mat(h,u)) for h in invs for u in W}
    assert squares==singular
    print('GF',q,'involutions',len(invs),'singular matrices incl zero',len(squares),'all squares covered')

if __name__=='__main__':
    for n in (1,2):
        for minus in (False,True):extraspecial(n,minus)
    for f,p in ((1,3),(2,7),(3,11)):field_check(f,p)

def counterexample_to_dropping_center_action():
    # K = D8 x C2; coordinate bits a,b,c,z with c=[a,b].
    def kmul(x,y):return x^y^((((x>>1)&1)*(y&1))<<2)
    a,b,c,z=1,2,4,8
    images=(a^z,b^z,c,z^c)
    def alpha(x):
        r=0
        for i in range(4):
            if x>>i&1:r=kmul(r,images[i])
        return r
    k0=kmul(a,b);ki=kmul(k0,c)
    assert alpha(k0)==k0 and kmul(k0,ki)==0
    assert len({alpha(k) for k in range(16)})==16
    assert all(alpha(kmul(k,l))==kmul(alpha(k),alpha(l)) for k,l in product(range(16),repeat=2))
    assert all(alpha(alpha(k))==kmul(kmul(k0,k),ki) for k in range(16))
    def gmul(x,y):
        k,i=x>>1,x&1;l,j=y>>1,y&1
        r=kmul(k,alpha(l) if i else l)
        if i and j:r=kmul(r,k0)
        return (r<<1)|(i^j)
    assert all(gmul(gmul(x,y),w)==gmul(x,gmul(y,w)) for x,y,w in product(range(32),repeat=3))
    assert all(gmul(0,x)==gmul(x,0)==x and any(gmul(x,y)==gmul(y,x)==0 for y in range(32)) for x in range(32))
    t=1;t2=gmul(t,t);t4=gmul(t2,t2)
    assert t4==c<<1 and gmul(t4,t4)==0
    assert all((alpha(k)^k)&3==0 for k in range(16))
    print('scope counterexample: |G|=32, K=D8 x C2, t order 8, trivial action on K/Z(K), nontrivial on Z(K)')

if __name__=='__main__':counterexample_to_dropping_center_action()
