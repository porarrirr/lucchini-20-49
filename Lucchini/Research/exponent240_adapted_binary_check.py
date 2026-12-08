#!/usr/bin/env python3
"""Exact regression for adapted binary doubled-log membership; not a crown test."""
from itertools import combinations
from random import Random


def pairs(n):
    return list(combinations(range(n), 2))


def wedge(a, b):
    return [(a[i]*b[j]-a[j]*b[i]) % 4 for i,j in pairs(len(a))]


def add(x, y, k=1):
    return [(a+k*b) % 4 for a,b in zip(x,y)]


def scale(x,k):
    return [k*a % 4 for a in x]


def word(n, letters):
    a=[0]*n; z=[0]*len(pairs(n))
    for l in letters:
        b=[0]*n; b[abs(l)-1]=1 if l>0 else 3
        z=add(z,wedge(a,b)); a=add(a,b)
    return a+z


def mask(v):
    return sum((x%2)<<i for i,x in enumerate(v))


def insert(basis,x):
    while x:
        p=x.bit_length()-1
        if p not in basis:
            basis[p]=x; return True
        x ^= basis[p]
    return False


def contains_binary(rows,t):
    b={}
    for row in rows: insert(b,row)
    return not insert(b,t)


def contains_mod4(rows,t):
    """Independent ordinary unit-pivot elimination then F2 on the even rows."""
    rows=[r[:] for r in rows]; t=t[:]; n=len(t)
    for j in range(n):
        k=next((i for i,r in enumerate(rows) if r[j]%2),None)
        if k is None: continue
        p=rows.pop(k); p=scale(p,p[j])
        rows=[add(r,p,-r[j]) for r in rows]
        t=add(t,p,-t[j])
    if any(x%2 for x in t): return False
    return contains_binary([mask([x//2 for x in r]) for r in rows],mask([x//2 for x in t]))


def inverse(T):
    n=len(T); a=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(T)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j]%2)
        a[j],a[k]=a[k],a[j]; a[j]=scale(a[j],a[j][j])
        for i in range(n):
            if i!=j: a[i]=add(a[i],a[j],-a[i][j])
    return [r[n:] for r in a]


def mv(A,v):
    return [sum(x*y for x,y in zip(r,v))%4 for r in A]


def adapted(n,seeds):
    b={}; cols=[]
    for s in seeds:
        if insert(b,mask(s[:n])): cols.append(s)
    d=len(cols); e=[word(n,[i+1]) for i in range(n)]
    for s in e:
        if insert(b,mask(s[:n])): cols.append(s)
    T=[list(r) for r in zip(*[s[:n] for s in cols])]
    C=[list(r) for r in zip(*[s[n:] for s in cols])]
    I=inverse(T); pp=pairs(n)
    W=[[ (I[i][k]*I[j][l]-I[i][l]*I[j][k])%4 for k,l in pp] for i,j in pp]
    def transform(s):
        a=mv(I,s[:n]); z=mv(W,add(s[n:],mv(C,a),-1)); return a,z
    def reduce(s):
        a,z=transform(s)
        assert all(x%2==0 for x in a[d:])
        assert all(z[k]%2==(a[i]*a[j])%2 for k,(i,j) in enumerate(pp))
        odd=[z[k]%2 for k,(i,j) in enumerate(pp) if j<d]
        small=[x//2 for x in a[d:]]+[z[k]//2 for k,(i,j) in enumerate(pp) if i>=d]
        assert all(x in (0,1) for x in small)
        return mask(odd+small),mask(small),mask(a[:d])
    return d,reduce


def conjugate_rows(n,seeds):
    e=[word(n,[i+1])[:n] for i in range(n)]
    return seeds+[[0]*n+scale(wedge(s[:n],u),2) for s in seeds for u in e]


def brute(rows,n):
    vals={tuple([0]*n)}
    for r in rows:
        vals={tuple(add(v,r,k)) for v in vals for k in range(4)}
    return vals


def lazy_membership(v, residual, target, d, k):
    """Solve coefficient equations; generate odd wedge constraints only on demand."""
    N=len(v); piv={}
    def col(values,j):
        return sum(((a>>j)&1)<<i for i,a in enumerate(values))
    def equation(a,b):
        while a:
            p=a.bit_length()-1
            if p not in piv:
                piv[p]=(a,b); return True
            old,ob=piv[p]; a^=old; b^=ob
        return b==0
    for j in range(k):
        if not equation(col(residual,j),(target>>j)&1): return False
    cols=[col(v,j) for j in range(d)]
    while True:
        c=0
        for p,(a,b) in sorted(piv.items()):
            if ((a&c).bit_count()&1)!=b: c|=1<<p
        for i,j in pairs(d):
            a=cols[i]&cols[j]
            if (a&c).bit_count()&1:
                if not equation(a,0): return False
                break
        else: return True


def main():
    rng=Random(2049240); comparisons=0; brute_comparisons=0; strict=0; example=None; lazy_checks=0
    for n in range(1,8):
        for trial in range(180):
            raw=[[rng.choice([-1,1])*rng.randint(1,n) for _ in range(rng.randrange(1,11))] for __ in range(rng.randrange(0,2*n+1))]
            seeds=[word(n,w) for w in raw]; rows=conjugate_rows(n,seeds)
            d,reduce=adapted(n,seeds); descriptors=[reduce(s) for s in seeds]; b=[x[0] for x in descriptors]; p=[x[1] for x in descriptors]; v=[x[2] for x in descriptors]
            for row in rows[len(seeds):]:
                # Pure commutator differences need not have group-log parity? They do: even z, zero a.
                assert reduce(row)==(0,0,0)
            full=brute(rows,len(word(n,[]))) if n<=3 and trial<15 else None
            for _ in range(24):
                w=[rng.choice([-1,1])*rng.randint(1,n) for __ in range(rng.randrange(0,12))]
                t=scale(word(n,w),2); tb,tp,_=reduce(t)
                exact=contains_mod4(rows,t); binary=contains_binary(b,tb); projected=contains_binary(p,tp)
                assert exact==binary and (not exact or projected)
                if trial<45:
                    assert exact==lazy_membership(v,p,tp,d,(n-d)*(n-d+1)//2); lazy_checks+=1
                if full is not None:
                    assert exact==(tuple(t) in full); brute_comparisons+=1
                if projected and not exact:
                    strict+=1
                    if example is None: example=(n,d,raw,w)
                comparisons+=1
    assert strict>0
    print('PASS',comparisons,'adapted-vs-mod4 decisions;',brute_comparisons,'brute-force cross-checks;',strict,'strict projection false positives;',lazy_checks,'lazy constraint comparisons')
    print('First strict control (n, dim D, seed words, square-root target word):',example)

if __name__=='__main__': main()
