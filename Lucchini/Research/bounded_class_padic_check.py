"""Exact UT_4(Z) regression for the bounded-class BCH exponent lemma.

No GAP library, no probabilistic arithmetic. For each tested t, D_t is
computed in UT_4(Z/(8*2**t)); the kernel of this reduction is contained in
D_t since the defining set includes every elementary transvection^4.
The comparison lattice is 6*span_Z2(log S), checked modulo 8 because it
contains 24 times each elementary matrix. This is not the crown calculation.
"""
from collections import deque
from itertools import product
from random import Random
import sys

IJ = [(i,j) for i in range(4) for j in range(i+1,4)]
POS = {ij:k for k,ij in enumerate(IJ)}
ZERO = (0,)*6
BASIS = [tuple(int(i==j) for i in range(6)) for j in range(6)]
ADJ = [BASIS[POS[i,i+1]] for i in range(3)]

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(k,a): return tuple(k*x for x in a)
def red(a,m): return tuple(x%m for x in a)
def matmul(a,b):
    return tuple(sum(a[POS[i,k]]*b[POS[k,j]] for k in range(i+1,j)) for i,j in IJ)

def conjugate(a,e,m):
    # (1+e)a(1-e)=a+ea-ae, for elementary e and strictly upper a.
    return red(add(add(a,matmul(e,a)),scale(-1,matmul(a,e))),m)

def orbit(seeds,m):
    seen=set(red(a,m) for a in seeds); todo=deque(seen)
    while todo:
        a=todo.popleft()
        for e in ADJ:
            b=conjugate(a,e,m)
            if b not in seen: seen.add(b);todo.append(b)
    return seen

def group_closure(gens,m,k):
    # Normalized matrix multiplication: (1+kA)(1+kB)=1+k(A+B+kAB).
    # k=0 is the additive case. Finite, so forward generators suffice.
    selected=[]; seen={ZERO}
    for g in sorted(set(gens)-{ZERO}):
        if g in seen: continue
        selected.append(g)
        todo=deque(seen)
        while todo:
            a=todo.popleft()
            for b in selected:
                c=red(add(add(a,b),scale(k,matmul(a,b))),m)
                if c not in seen: seen.add(c);todo.append(c)
    return seen

def log6(a):
    a2=matmul(a,a);a3=matmul(a2,a)
    return add(add(scale(6,a),scale(-3,a2)),scale(2,a3))

def power_normalized(a,n):
    # (1+A)^n=1+(n/2)*(2A+(n-1)A^2+((n-1)(n-2)/3)A^3).
    a2=matmul(a,a);a3=matmul(a2,a)
    q,r=divmod((n-1)*(n-2),3); assert r==0
    return add(add(scale(2,a),scale(n-1,a2)),scale(q,a3))

def main():
    rng=Random(2049)
    seeds0=[scale(4,b) for b in BASIS]
    cases=[seeds0, seeds0+[(2,0,0,2,0,2)], seeds0+[(0,1,0,0,0,0)]]
    witnesses=list(product(range(2),repeat=6))+[tuple(rng.randrange(-5,6) for _ in range(6)) for _ in range(192)]
    total=0
    for i,seeds in enumerate(cases):
        l=group_closure(orbit([log6(a) for a in seeds],8),8,0)
        ws=witnesses+seeds
        expected=[red(log6(w),8) in l for w in ws]
        for t in range(3,6):
            n=2**t; k=n//2; m=16
            d=group_closure(orbit([power_normalized(a,n) for a in seeds],m),m,k%m)
            observed=[red(power_normalized(w,n),m) in d for w in ws]
            assert observed==expected, (i,t,[(w,x,y) for w,x,y in zip(ws,observed,expected) if x!=y][:2])
            total+=len(ws)
            print(f'case={i} t={t} lattice_mod8={len(l)} subgroup_normalized_mod16={len(d)} positives={sum(expected)}/{len(ws)}')
    print(f'Python {sys.version.split()[0]} PASS: {total} exact membership comparisons; UT4(Z), class <=3; no crown enumeration')

if __name__=='__main__': main()
