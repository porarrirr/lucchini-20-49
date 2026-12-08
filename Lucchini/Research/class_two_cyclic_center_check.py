#!/usr/bin/env python3
"""Finite sanity checks for the class-two central-commutator lemma.
Pure Python; not a search for counterexamples to Lucchini 20.49.
"""
from itertools import product


def fm(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return c


def mm(a,b):
    return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[j+2])
                 for i in range(2) for j in range(2))


def det(a):return fm(a[0],a[3])^fm(a[1],a[2])


def xor(a,b):return tuple(x^y for x,y in zip(a,b))


def crown_squares():
    vs=list(product(range(4),repeat=4));I=(1,0,0,1);Z=(0,0,0,0)
    hs=[h for h in vs if det(h)==1 and h!=I and mm(h,h)==I]
    rank1={v for v in vs if v!=Z and det(v)==0}
    squares={xor(v,mm(h,v)) for v in vs for h in hs}-{Z}
    assert len(hs)==15 and len(rank1)==75 and squares==rank1
    generated={Z}
    for w in rank1:generated|={xor(v,w) for v in generated}
    assert len(generated)==256
    print('rank-one translations:',len(rank1),'all are squares of bad order-four elements')


def beta(u,v):
    return (((u&3)&(v>>2)).bit_count()^((v&3)&(u>>2)).bit_count())&1


def apply(cols,v):
    w=0
    for i,c in enumerate(cols):
        if (v>>i)&1:w^=c
    return w


def symplectic_checks():
    I=tuple(1<<i for i in range(4));orders={};tested=0
    for cols in product(range(16),repeat=4):
        if any(beta(cols[i],cols[j])!=beta(I[i],I[j]) for i in range(4) for j in range(i+1,4)):continue
        a=[apply(cols,v) for v in range(16)]
        assert len(set(a))==16
        a2=[a[a[v]] for v in range(16)];a3=[a[a2[v]] for v in range(16)]
        if any(a2[a2[v]]!=v for v in range(16)):continue
        o=1 if a==list(range(16)) else 2 if a2==list(range(16)) else 4
        orders[o]=orders.get(o,0)+1
        p=[list(range(16)),a,a2,a3];vanishes=True
        for u,v in product(range(16),repeat=2):
            mixed=sum(beta(p[i][v],p[j][u]) for i in range(4) for j in range(i+1,4))&1
            assert mixed==beta(v,a[u]^a3[u])
            if mixed:vanishes=False
            tested+=1
        assert vanishes==(o<=2)
    assert orders[4]>0
    print('symplectic automorphisms of order dividing four:',orders,'mixed checks:',tested)


def center_checks():
    for n,m in product((1,2),(2,4)):
        vs=list(range(1<<(2*n)));mask=(1<<n)-1
        def mul(a,b):
            v,z=a;w,t=b
            return v^w,(z+t+(m//2)*(((v>>n)&(w&mask)).bit_count()&1))%m
        es=list(product(vs,range(m)));I=(0,0)
        def inv(a):return next(b for b in es if mul(a,b)==I)
        for a in es:assert mul(mul(a,a),mul(a,a))==I
        inn={tuple(mul(mul(a,(1<<i,0)),inv(a))[1] for i in range(2*n)) for a in es}
        assert inn==set(product((0,m//2),repeat=2*n))
        print('cyclic center',m,'kernel order',len(es),'central shifts all inner:',len(inn))

if __name__=='__main__':
    crown_squares();symplectic_checks();center_checks()
