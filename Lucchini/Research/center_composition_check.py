"""Exact controls for center composition-factor obstruction, not a GAP search."""
from itertools import product
from sys import version


def fm(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a&4: a^=7
    return r


def trace(a): return a^fm(a,a)
def va(a,b): return (a[0]^b[0],a[1]^b[1])
def B(a,b): return trace(fm(a[0],b[1])^fm(a[1],b[0]))
def q(a): return trace(fm(a[0],a[1]))
def mv(h,a): return (fm(h[0],a[0])^fm(h[1],a[1]),fm(h[2],a[0])^fm(h[3],a[1]))
def mm(h,j):
    a,b=mv(h,(j[0],j[2])),mv(h,(j[1],j[3]))
    return (a[0],b[0],a[1],b[1])
V=list(product(range(4),repeat=2)); zero=(0,0)
H=[h for h in product(range(4),repeat=4) if fm(h[0],h[3])^fm(h[1],h[2])==1]
W=list(product(V,repeat=2)); I=(1,0,0,1)
Wbasis=[(v,zero) for v in [(1,0),(2,0),(0,1),(0,2)]]+[(zero,v) for v in [(1,0),(2,0),(0,1),(0,2)]]
assert len(H)==60 and len(W)==256
assert all(q(va(a,b))==q(a)^q(b)^B(a,b) for a,b in product(V,repeat=2))
assert all(B(mv(h,a),mv(h,b))==B(a,b) for h in H for a,b in product(V,repeat=2))
assert all({mv(h,a) for h in H}==set(V)-{zero} for a in V if a!=zero)

# A=C_(2 or 4) x V^r x F2^tail. W acts on one or two natural
# factors. In length 3 use a quadratic correction in the central slot;
# H then needs a compensating linear shear. All maps are additive in A.
def check(mod,r,tail):
    assert not tail or r==1
    scale=mod//2
    all_a=list(product(range(mod),*([V]*r),range(2 if tail else 1)))
    basis=[(1,*([zero]*r),0)]
    for i in range(r):
        for v in [(1,0),(2,0),(0,1),(0,2)]:
            aa=[zero]*r; aa[i]=v; basis.append((0,*aa,0))
    if tail:basis.append((0,zero,1))
    def add(x,y):return ((x[0]+y[0])%mod,*(va(a,b) for a,b in zip(x[1:-1],y[1:-1])),x[-1]^y[-1])
    def act(w,x):
        a=x[1:-1]; t=x[-1]
        d=sum(B(w[i],a[i]) for i in range(r))%2
        if tail:d^=t*q(w[0])
        b=tuple(va(a[i],w[i]) if tail and t else a[i] for i in range(r))
        return ((x[0]+scale*d)%mod,*b,t)
    def ha(h,x):
        a=x[1:-1]; b=tuple(mv(h,y) for y in a)
        d=(q(a[0])^q(b[0])) if tail else 0
        return ((x[0]+scale*d)%mod,*b,x[-1])
    # Check additivity against generators, hence on the whole abelian group.
    for w in Wbasis:
        for a in all_a:
            for b in basis: assert act(w,add(a,b))==add(act(w,a),act(w,b))
    for h in H:
        for a in all_a:
            for b in basis: assert ha(h,add(a,b))==add(ha(h,a),ha(h,b))
    # Full W and H multiplication, and full conjugation, on generators of A.
    for w in W:
        for u in W:
            v=(va(w[0],u[0]),va(w[1],u[1]))
            for a in basis: assert act(w,act(u,a))==act(v,a)
    for h in H:
        for j in H:
            for a in basis: assert ha(h,ha(j,a))==ha(mm(h,j),a)
        for w in W:
            hw=(mv(h,w[0]),mv(h,w[1]))
            for a in basis: assert ha(h,act(w,a))==act(hw,ha(h,a))
    U={a for a in all_a if all(act(w,a)==a for w in Wbasis)}
    U2={a for a in all_a if all(add(act(w,a),neg(a,mod)) in U for w in Wbasis)}
    ker={w for w in W if all(act(w,a)==a for a in basis)}
    assert len(U)==mod and all(a[1:-1]==tuple([zero]*r) and a[-1]==0 for a in U)
    assert len(U2)==mod*16**r
    assert len(ker)==(16 if r==1 else 1)
    print(f'A=C{mod} x V^{r} x F2^{tail}: |A|={len(all_a)}, |A^W|={len(U)}, |A2|={len(U2)}, |kernel_W|={len(ker)}')


def neg(a,mod):return ((-a[0])%mod,*a[1:])


def norm_check():
    # For an abelian center A=(Z/4)^2 check the fourfold expression and
    # comparison under addition of an order-dividing-two central defect.
    A=list(product(range(4),repeat=2)); add=lambda x,y:tuple((a+b)%4 for a,b in zip(x,y))
    mul=lambda n,x:tuple(n*a%4 for a in x)
    count=0
    for a,b,c,d in product(range(4),repeat=4):
        if (a*d-b*c)%2!=1:continue
        t=lambda x:((a*x[0]+b*x[1])%4,(c*x[0]+d*x[1])%4)
        if any(t(t(t(t(x))))!=x for x in A):continue
        for z in A:
            N=lambda x:add(add(mul(3,x),mul(2,t(x))),t(t(x)))
            for u in A:
                if mul(2,u)!=(0,0):continue
                assert N(add(z,u))==add(N(z),add(u,t(t(u))))
                count+=1
    print('central norm comparison:',count,'exact tuples')

if __name__=='__main__':
    for mod in (2,4):
        for r,tail in ((1,0),(1,1),(2,0)):check(mod,r,tail)
    norm_check()
    print('PASS Python',version.split()[0])
