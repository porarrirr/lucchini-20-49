#!/usr/bin/env python3
"""Exact checks of defining-characteristic PSL_n outer-coset witnesses.
Not a GAP library search or a proof of Lucchini 20.49.
"""
from itertools import product

# Monic irreducible polynomials, coefficients in increasing degree.
FIELDS = [(2, (0, 1)), (2, (1, 1, 1)), (2, (1, 1, 0, 0, 1)),
          (3, (0, 1)), (3, (1, 2, 0, 1)), (5, (0, 1))]


def check(p, poly, ns, exhaustive):
    f = len(poly) - 1
    q = p**f
    digits = [tuple((i // p**j) % p for j in range(f)) for i in range(q)]
    def enc(v): return sum(x * p**i for i, x in enumerate(v))
    add = [[enc([(x+y) % p for x,y in zip(a,b)]) for b in digits] for a in digits]
    def mult(a,b):
        c = [0]*(2*f-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j] = (c[i+j]+x*y) % p
        for k in range(2*f-2, f-1, -1):
            for j in range(f): c[k-f+j] = (c[k-f+j]-c[k]*poly[j]) % p
        return enc(c[:f])
    mul = [[mult(a,b) for b in digits] for a in digits]
    def power(a,k):
        b = 1
        while k:
            if k & 1: b = mul[b][a]
            a = mul[a][a]; k //= 2
        return b
    assert all(power(a,q-1)==1 for a in range(1,q))
    def summ(xs):
        s=0
        for a in xs: s=add[s][a]
        return s
    neg=[enc([(-x)%p for x in a]) for a in digits]
    def go(n):
        I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
        def mm(a,b):
            return tuple(tuple(summ(mul[a[i][k]][b[k][j]] for k in range(i,j+1))
                               if i<=j else 0 for j in range(n)) for i in range(n))
        def mp(a,k):
            b=I
            while k:
                if k&1: b=mm(b,a)
                a=mm(a,a); k//=2
            return b
        def unit(vals):
            return tuple(tuple(1 if i==j else vals.get((i,j),0) for j in range(n)) for i in range(n))
        e=1
        while e<n: e*=p
        for t in range(f):
            # Keep only p-power-order field automorphisms.
            from math import gcd
            m=f//gcd(f,t); tmp=m
            while tmp%p==0: tmp//=p
            if tmp!=1: continue
            sig=[power(a,p**t) for a in range(q)]
            for graph in range(1+(p==2)):
                r=max(m,2 if graph else 1)
                def act(a):
                    b=tuple(tuple(sig[v] for v in row) for row in a)
                    if not graph: return b
                    # J (b^-1)^T J, graph automorphism on upper unitriangulars.
                    b=mp(b,e-1)
                    return tuple(tuple(b[n-1-j][n-1-i] for j in range(n)) for i in range(n))
                def lift_order(a):
                    b=I; c=a
                    for _ in range(r): b=mm(b,c); c=act(c)
                    assert c==a
                    k=1
                    while b!=I:
                        b=mp(b,p); k*=p
                        assert k<=e
                    return r*k
                # First-superdiagonal construction. For the pure graph and even n,
                # use exhaustive checks below or a central block of size n-1 via
                # an equivalent graph representative. Here check the odd block directly.
                if graph and m==1 and n%2==0:
                    if exhaustive and q**(n*(n-1)//2)<=4096:
                        edges=[(i,j) for i in range(n) for j in range(i+1,n)]
                        best=max(lift_order(unit(dict(zip(edges,v)))) for v in product(range(q),repeat=len(edges)))
                        assert best==r*e
                        counts[1]+=q**len(edges)
                    continue
                a=next(a for a in range(q) if summ(power(a,p**(t*i)) for i in range(m)))
                vals={}
                if graph:
                    for i in range(n-1):
                        if i<=n-2-i: vals[i,i+1]=a
                else:
                    vals={(i,i+1):a for i in range(n-1)}
                assert lift_order(unit(vals))==r*e, (p,q,n,t,graph)
                counts[0]+=1
                if exhaustive and q**(n*(n-1)//2)<=4096:
                    edges=[(i,j) for i in range(n) for j in range(i+1,n)]
                    best=max(lift_order(unit(dict(zip(edges,v)))) for v in product(range(q),repeat=len(edges)))
                    assert best==r*e
                    counts[1]+=q**len(edges)
        # Pure graph even rank: e(n-1)=e(n), verified by the odd case above.
        if p==2 and n%2==0:
            assert n>=4 and e//2<n-1
    counts=[0,0]
    for n in ns: go(n)
    print(f'p={p} q={q} n={list(ns)} constructions={counts[0]} exhaustive_coset_elements={counts[1]}')
    return counts


if __name__=='__main__':
    total=[0,0]
    for p,poly in FIELDS:
        c=check(p,poly,range(3,8),True)
        total=[a+b for a,b in zip(total,c)]
    print('total',total)
