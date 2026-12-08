#!/usr/bin/env python3
"""Exact finite arithmetic for the fixed F4 crown, no external dependencies."""
from itertools import product, combinations
from collections import deque

F = range(4)
I = (1, 0, 0, 1)
O = (0, 0, 0, 0)

def mul(a, b):
    x = 0
    while b:
        if b & 1:
            x ^= a
        a <<= 1
        if a & 4:
            a ^= 7
        b >>= 1
    return x

def add(a, b):
    return tuple(x ^ y for x, y in zip(a, b))

def mm(a, b):
    return tuple(mul(a[2*i], b[j]) ^ mul(a[2*i+1], b[2+j])
                 for i in range(2) for j in range(2))

def det(w):
    a,b,c,d = w
    return mul(a,d) ^ mul(b,c)

def times(q, r):
    w,h = q; v,k = r
    return add(w, mm(h,v)), mm(h,k)

ONE = O,I
H = [h for h in product(F, repeat=4) if det(h)==1]
W = list(product(F, repeat=4))
Q = [(w,h) for h in H for w in W]
HI = {h:i for i,h in enumerate(H)}
GEN = [(I,I),(O,(0,1,1,1)),(O,(0,1,1,2))]

class Basis:
    def __init__(self): self.p = {}
    def add(self,v):
        while v:
            i = v.bit_length()-1
            if i not in self.p:
                self.p[i] = v
                return v
            v ^= self.p[i]
        return 0
    def __len__(self): return len(self.p)

def bits(v):
    while v:
        b=v&-v; yield b.bit_length()-1; v^=b

def apply(cols,v):
    r=0
    for i in bits(v): r^=cols[i]
    return r

def square_coord(w):
    t=sum(a<<(2*i) for i,a in enumerate(w))
    v=t
    for j,(a,b) in enumerate(combinations(range(8),2),8):
        if (t>>a)&(t>>b)&1: v|=1<<j
    return v

def wc(w):
    a,b,c,d=w
    terms=(a,b,c,d,mul(a,c),mul(a,d)^mul(b,c),mul(b,d))
    return 1 | sum(v<<(1+2*i) for i,v in enumerate(terms))

def coord(q):
    w,h=q
    return wc(w)<<(15*HI[h])

def basis_words(h):
    yield [(O,h)]
    for i in range(4):
        for c in (1,2):
            w=tuple(c if j==i else 0 for j in range(4))
            yield [(O,h),(w,h)]
    for i,j in [(0,2),(0,3),(1,3)]:
        for c in (1,2):
            w=tuple(1 if k==i else 0 for k in range(4))
            v=tuple(c if k==j else 0 for k in range(4))
            yield [(O,h),(w,h),(v,h),(add(w,v),h)]

def sum_xor(xs):
    s=0
    for x in xs:s^=x
    return s

def translate_cols(g,left):
    return [sum_xor(coord(times(g,r) if left else times(r,g)) for r in word)
            for h in H for word in basis_words(h)]

def main():
    seen={ONE}; todo=deque([ONE])
    while todo:
        q=todo.popleft()
        for g in GEN:
            r=times(q,g)
            if r not in seen: seen.add(r);todo.append(r)
    assert len(seen)==len(Q)==15360
    assert times(times(GEN[1],GEN[1]),GEN[1])==ONE
    assert times(times(times(times(GEN[2],GEN[2]),GEN[2]),GEN[2]),GEN[2])==ONE
    # The universal quadratic space on an 8-dimensional binary space has
    # 8 square and 28 polarization coordinates.
    allsq=Basis(); badsq=Basis()
    for w in W:
        allsq.add(square_coord(w))
        if det(w)==0: badsq.add(square_coord(w))
    assert (len(allsq),len(badsq))==(36,34)
    print('quadratic square space:',len(allsq),'rank-one span:',len(badsq),flush=True)
    # Same-image-line products vanish in the norm ring. The explicit
    # coordinate quotient has 15 basis elements for each H element.
    linechecks=0
    for u in W:
        if det(u) or u==O: continue
        # A nonzero column of u determines its image line.
        col=(u[0],u[2]) if u[0] or u[2] else (u[1],u[3])
        vs=[(mul(col[0],a),mul(col[0],b),mul(col[1],a),mul(col[1],b))
            for a,b in product(F,repeat=2)]
        for v in vs:
            assert wc(O)^wc(u)^wc(v)^wc(add(u,v))==0
            linechecks+=1
    words=[word for h in H for word in basis_words(h)]
    assert len(words)==900
    assert all(sum_xor(map(coord,word))==1<<i for i,word in enumerate(words))
    actions=[translate_cols(g,l) for g in GEN for l in (True,False)]
    for q in Q:
        for (g,l),cols in zip(product(GEN,(True,False)),actions):
            assert apply(cols,coord(q))==coord(times(g,q) if l else times(q,g))
    # Norm ideal in the exact 900-dimensional quotient.
    B=Basis(); work=deque(); bad=order4=good=0
    squares=set()
    for q in Q:
        q2=times(q,q); q4=times(q2,q2)
        if q4!=ONE:continue
        w,h=q
        if h==I and det(w):good+=1;continue
        bad+=1
        if q2!=ONE:order4+=1;squares.add(q2)
        row=coord(ONE)^coord(q)^coord(q2)^coord(times(q2,q))
        v=B.add(row)
        if v:work.append(v)
    assert (bad,order4,good)==(3916,3600,180)
    assert squares=={(w,I) for w in W if w!=O and det(w)==0}
    while work:
        v=work.popleft()
        for cols in actions:
            u=B.add(apply(cols,v))
            if u:work.append(u)
    d=900-len(B)
    g=GEN[2]; powers=[ONE]
    for _ in range(4): powers.append(times(powers[-1],g))
    base=len(B)
    for word in words:
        B.add(sum_xor(coord(times(p,r)) for p in powers for r in word))
    e=len(B)-base
    assert (d,e)==(82,26)
    # Euler characteristic calculation for the relative free cover.
    # F_W has index 60, torsion-free, Euler characteristic -88.
    free_rank=1+60*(30-5-3)//15
    vdim=free_rank-8+36-34
    assert (free_rank,vdim)==(89,83)
    assert (vdim//2)*2==82
    print('Q generation:',len(seen),'BAD:',bad,'order4:',order4,'GOOD:',good)
    print('rank-one square coverage:',len(squares),'line checks:',linechecks)
    print('norm quotient dimension:',d,'C5 averaged dimension:',e)
    print('relative free rank:',free_rank,'universal V dimension:',vdim)
    print('minimal selective kernel bounds: |Z(K)| <= 2^27, |K/Z(K)| <= 2^82, |K| <= 2^109')


# A second calculation: H-invariant alternating commutator forms on the
# universal 83-dimensional elementary quotient described in the paper.
class Coordinates:
    def __init__(self): self.p={}
    def insert(self,v,c):
        while v:
            i=v.bit_length()-1
            if i not in self.p:self.p[i]=(v,c);return True
            w,d=self.p[i];v^=w;c^=d
        assert not c
        return False
    def reduce(self,v):
        c=0
        while v:
            i=v.bit_length()-1
            if i not in self.p:return None
            w,d=self.p[i];v^=w;c^=d
        return c

def dependencies(cols):
    p={};out=[]
    for i,v in enumerate(cols):
        c=1<<i
        while v:
            j=v.bit_length()-1
            if j not in p:p[j]=(v,c);break
            w,d=p[j];v^=w;c^=d
        if not v:out.append(c)
    return out

def permute(v,perm):return sum(1<<perm[i] for i in bits(v))

def forms():
    hs=[g[1] for g in GEN[1:]]
    r0=dependencies([sum(a<<(2*i) for i,a in enumerate(h)) for h in H])
    assert len(r0)==52
    rco=Coordinates()
    for i,v in enumerate(r0):assert rco.insert(v,1<<i)
    # Cayley graph of H with y,z oriented edges; one cycle relation for
    # each coset of C3 and C5. H acts by left translation.
    boundary=[(1<<HI[h])^(1<<HI[mm(h,g)]) for g in hs for h in H]
    cycles=dependencies(boundary);assert len(cycles)==61
    lco=Coordinates();tors=[]
    for j,g in enumerate(hs):
        visited=set()
        for h in H:
            if h in visited:continue
            q=h;cyc=0
            while q not in visited:
                visited.add(q);cyc^=1<<(60*j+HI[q]);q=mm(q,g)
            assert q==h
            assert lco.insert(cyc,0);tors.append(cyc)
    assert len(tors)==32
    l=[]
    for v in cycles:
        if lco.reduce(v) is None:
            assert lco.insert(v,1<<len(l));l.append(v)
    assert len(l)==29
    def mat(g):
        perm=[HI[mm(g,h)] for h in H]
        lp=perm+[60+i for i in perm]
        cols=[1,2]
        for v in r0:
            z=rco.reduce(permute(v,perm));assert z is not None;cols.append(z<<2)
        for v in l:
            z=lco.reduce(permute(v,lp));assert z is not None;cols.append(z<<54)
        return cols
    mats=list(map(mat,hs));n=83
    for a,k in zip(mats,(3,5)):
        for i in range(n):
            z=1<<i
            for _ in range(k):z=apply(a,z)
            assert z==1<<i
    pairs=list(combinations(range(n),2));pindex={ij:i for i,ij in enumerate(pairs)}
    pcol=[[0 if i==j else 1<<pindex[min(i,j),max(i,j)] for j in range(n)] for i in range(n)]
    B=Basis()
    for a in mats:
        for idx,(i,j) in enumerate(pairs):
            v=1<<idx
            for u in bits(a[i]):
                for w in bits(a[j]):v^=pcol[u][w]
            B.add(v)
    nullity=len(pairs)-len(B)
    assert (len(B),nullity)==(3322,81)
    print('H-invariant alternating forms:',len(pairs),'coordinates, rank',len(B),'dimension',nullity)
    # Coinvariants of A and fixed-form checks (the two determinant directions
    # are a trivial direct summand, so their mutual alternating pairing survives).
    assert B.add(1<<pindex[0,1])!=0
    # Recover one form for each free coordinate by triangular back substitution
    # in the unmodified row basis (recompute after the preceding check).
    B=Basis()
    for a in mats:
        for idx,(i,j) in enumerate(pairs):
            v=1<<idx
            for u in bits(a[i]):
                for w in bits(a[j]):v^=pcol[u][w]
            B.add(v)
    free=[i for i in range(len(pairs)) if i not in B.p]
    def form_from_free(s):
        for i,v in sorted(B.p.items()):
            if (s&v).bit_count()&1:s^=1<<i
        assert all(not ((s&v).bit_count()&1) for v in B.p.values())
        return s
    # Exact regression: all computed independent solution vectors satisfy
    # all the reduced equations, and their free-coordinate projections are units.
    common=Basis()
    for i in free:
        f=form_from_free(1<<i)
        rows=[0]*n
        for idx in bits(f):
            u,v=pairs[idx];rows[u]^=1<<v;rows[v]^=1<<u
        for row in rows:common.add(row)
    assert len(common)==n
    print('common radical dimension:',n-len(common),'common-radical upper rank:',2*(len(common)//2))
    # A concrete nondegenerate-as-possible (rank 82) form would show the
    # even-dimensional upper bound cannot be improved using H action alone.
    import random
    rng=random.Random(20261208);maxrank=0
    for _ in range(128):
        f=form_from_free(sum(1<<i for i in free if rng.randrange(2)))
        rr=[0]*n
        for idx in bits(f):
            i,j=pairs[idx];rr[i]^=1<<j;rr[j]^=1<<i
        br=Basis()
        for r in rr:br.add(r)
        maxrank=max(maxrank,len(br))
        if maxrank==70:break
    assert maxrank==70
    # Direct evaluation on every pair of transformed basis vectors.
    for a in mats:
        for idx,(i,j) in enumerate(pairs):
            val=sum((rr[u] & a[j]).bit_count() for u in bits(a[i])) & 1
            assert val==(f>>idx)&1
    print('exhibited invariant alternating rank:',maxrank)
    # Any H-equivariant map A -> A* has a forced kernel when the
    # multiplicity of a self-dual simple in the socle exceeds the head.
    def homdim(src,dst):
        a,b=len(src[0]),len(dst[0]);bb=Basis()
        for u,v in zip(src,dst):
            rows=[sum(1<<j for j,c in enumerate(v) if c>>i&1) for i in range(b)]
            for j in range(a):
                for i in range(b):
                    x=sum(1<<(k*b+i) for k in bits(u[j]))
                    x^=rows[i]<<(j*b)
                    bb.add(x)
        return a*b-len(bb)
    def nat(g):
        return [sum(c<<(2*i) for i,c in enumerate((mul(g[0],x)^mul(g[1],y),mul(g[2],x)^mul(g[3],y))))
                for x,y in [(1,0),(2,0),(0,1),(0,2)]]
    # Five points of P^1(F4), with representative (1,z) or (0,1).
    lines=[(1,z) for z in F]+[(0,1)]
    def pline(g,p):
        x,y=p;a=mul(g[0],x)^mul(g[1],y);b=mul(g[2],x)^mul(g[3],y)
        if not a:return 4
        return next(z for z in F if mul(a,z)==b)
    def stein(g):
        perm=[pline(g,p) for p in lines]
        return [((1<<perm[i])^(1<<perm[4]))&15 for i in range(4)]
    forced=0
    for name,sm in [('trivial',[[1],[1]]),('natural',list(map(nat,hs))),('five-point augmentation',list(map(stein,hs)))]:
        d=len(sm[0]);end=homdim(sm,sm);soc=homdim(sm,mats);head=homdim(mats,sm)
        assert soc%end==head%end==0
        forced+=d*max(0,(soc-head)//end)
        print('simple',name,'dimension',d,'endomorphism dim',end,'socle multiplicity',soc//end,'head multiplicity',head//end)
    assert forced==12
    assert 2*((n-forced)//2)==70
    print('forced radical from socle/head imbalance:',forced,'upper alternating rank:',2*((n-forced)//2))
    print('refined minimal kernel bound: |K| <= 2^97')

if __name__=='__main__':
    main()
    forms()
