#!/usr/bin/env python3
"""Exact small permutation-group checks of the p-local normalizer descent."""
from itertools import permutations
from math import factorial
from sys import version

def mul(a,b): return tuple(a[i] for i in b)
def inv(a): return tuple(a.index(i) for i in range(len(a)))
def odd(a): return sum(a[i]>a[j] for i in range(len(a)) for j in range(i+1,len(a)))%2
def order(a):
    one=tuple(range(len(a))); b=a; k=1
    while b!=one: b=mul(b,a); k+=1
    return k

def ppart(n,p):
    k=1
    while n%p==0: n//=p; k*=p
    return k

def generated(gens,one):
    seen={one}; queue=[one]
    for a in queue:
        for b in gens:
            c=mul(a,b)
            if c not in seen: seen.add(c); queue.append(c)
    return seen

def sylow(G,p,one):
    P={one}; want=ppart(len(G),p)
    while len(P)<want:
        for x in G-P:
            S=generated(tuple(P)+(x,),one)
            if ppart(len(S),p)==len(S): P=S; break
        else: raise AssertionError('Sylow extension missing')
    return P

def normal(G,N):
    return all(mul(mul(g,n),inv(g)) in N for g in G for n in N)

def run():
    checks=0; strict=0
    for n in (3,4,5):
        one=tuple(range(n)); S=set(permutations(range(n)))
        A={a for a in S if not odd(a)}
        families=[{one},A,S]
        if n==4:
            V={one}|{a for a in A if order(a)==2}; families.insert(1,V)
        for G in (S,A):
            assert len(S)==factorial(n)
            subs=[N for N in families if N<=G and normal(G,N)]
            orders={g:order(g) for g in G}
            for p in (2,3,5):
                for N in subs:
                    P=sylow(N,p,one)
                    U={g for g in G if all(mul(mul(g,x),inv(g)) in P for x in P)}
                    assert {mul(a,b) for a in N for b in U}==G
                    assert ppart(len(U),p)==ppart(len(G),p)
                    assert max(ppart(orders[g],p) for g in U)==max(ppart(orders[g],p) for g in G)
                    for K in subs:
                        if K<=N and ppart(len(N)//len(K),p)==len(N)//len(K):
                            assert {mul(a,b) for a in K for b in U}==G
                            checks+=1; strict+=len(U)<len(G)
    print(f'Python {version.split()[0]}: {checks} eligible (G,N,K,p) checks; {strict} strict normalizer reductions')

if __name__=='__main__': run()
