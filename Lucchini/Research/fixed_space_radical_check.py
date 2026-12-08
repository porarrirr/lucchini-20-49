"""Exact finite checks for fixed-space-radical-crown, Python 3.13+.
Not a search for selective extensions or a formal proof.
"""
from itertools import product, permutations


def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z


def tr(a):return a^mul(a,a)
def det(a,b):return mul(a[0],b[1])^mul(a[1],b[0])
def hact(h,v):return (mul(h[0],v[0])^mul(h[1],v[1]),mul(h[2],v[0])^mul(h[3],v[1]))


def xor(a,b):return tuple(x^y for x,y in zip(a,b))


def geometry():
    D=range(4); V=list(product(D,repeat=2)); W=list(product(V,repeat=2))
    H=[h for h in product(D,repeat=4) if det(h[:2],h[2:])==1]
    I=(1,0,0,1)
    invol=[h for h in H if h!=I and all(hact(h,hact(h,v))==v for v in V)]
    assert len(H)==60 and len(invol)==15
    image=set()
    for h in invol:
        image.update(xor(v,hact(h,v)) for v in V)
    assert image==set(V)
    # All invariant scalar pairings parameterized by trace-determinants.
    # Polarization with every transvection implies symmetry and zero diagonal.
    n_pairs=n_survive=n_diag=0
    for a,b,c,d in product(D,repeat=4):
        def F(x,y):
            return tr(mul(a,det(x[0],y[0]))^mul(b,det(x[0],y[1]))^mul(c,det(x[1],y[0]))^mul(d,det(x[1],y[1])))
        ok=True
        for h in invol:
            for u,v in product(V,repeat=2):
                Nu=xor(u,hact(h,u));Nv=xor(v,hact(h,v))
                n_pairs+=1
                if F((Nu,(0,0)),((0,0),v))!=F(((0,0),Nv),(u,(0,0))):
                    ok=False;break
            if not ok:break
        assert ok==(b==c)
        if ok:
            n_survive+=1
            for w in W:
                assert F(w,w)==0;n_diag+=1
    return len(H),len(invol),n_pairs,n_survive,n_diag


def boundary():
    # A5 conjugates its six Sylow-5 subgroups transitively.
    ps=list(permutations(range(5))); e=tuple(range(5))
    A=[p for p in ps if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0]
    def comp(a,b):return tuple(a[b[i]] for i in range(5))
    def inverse(a):return tuple(a.index(i) for i in range(5))
    syl=set()
    for g in A:
        t=e;cyc=set()
        for _ in range(5):cyc.add(t);t=comp(t,g)
        if len(cyc)==5 and t==e:syl.add(frozenset(cyc))
    syl=list(syl);assert len(syl)==6
    actions=[]
    for g in A:
        gi=inverse(g)
        actions.append(tuple(syl.index(frozenset(comp(comp(g,x),gi) for x in S)) for S in syl))
    def act(g,x):return sum(1<<g[i] for i in range(6) if x>>i&1)
    def B(x,y):return ((x&y).bit_count()^ (x.bit_count()*y.bit_count()))&1
    def q(x):n=x.bit_count();return (n*(n-1)//2)&1
    assert {g[0] for g in actions}==set(range(6))
    fixed=[x for x in range(64) if all(act(g,x)==x for g in actions)]
    assert fixed==[0,63] and B(63,63)==0 and q(63)==1
    for x in range(64):
        if x:assert any(B(x,y) for y in range(64))
        for y in range(64):assert q(x^y)==q(x)^q(y)^B(x,y)
    for g in actions:
        for x in range(64):assert q(act(g,x))==q(x)
    return len(A),len(syl),len(fixed),q(63)


if __name__=='__main__':
    print('geometry:',geometry());print('boundary:',boundary());print('PASS')
