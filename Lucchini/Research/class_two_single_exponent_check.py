"""Exact small free class-two quotient checks; not a crown calculation."""
from itertools import product
from math import gcd
from random import Random
from collections import deque

# (a,b,c) means x^a y^b z^c, z=[x,y] in convention xy=yxz.
# Quotient by all eighth powers: a,b modulo 8, c modulo 4.
E=(0,0,0)
G=list(product(range(8),range(8),range(4)))
def mul(x,y):
    a,b,c=x; d,e,f=y
    return ((a+d)%8,(b+e)%8,(c+f-b*d)%4)
def powr(x,n):
    a,b,c=x
    return (n*a%8,n*b%8,(n*c-n*(n-1)//2*a*b)%4)
def subgen(seeds):
    seen={E}; todo=deque([E]); seeds=set(seeds)
    while todo:
        x=todo.popleft()
        for y in seeds:
            z=mul(x,y)
            if z not in seen:
                seen.add(z);todo.append(z)
    return seen
def normal_powers(seeds,n):
    # Conjugates of each seed power differ by powers of basic commutators.
    rel=[]
    for s in seeds:
        a,b,_=s
        rel += [powr(s,n),(0,0,n*a%4),(0,0,n*b%4)]
    return subgen(rel)
def lam(x):
    a,b,c=x
    return (a%4,b%4,(2*c+a*b)%4)
def addgen(seeds):
    seen={E};todo=deque([E]);seeds=set(seeds)
    while todo:
        x=todo.popleft()
        for y in seeds:
            z=tuple((i+j)%4 for i,j in zip(x,y))
            if z not in seen:
                seen.add(z);todo.append(z)
    return seen

def main():
    for d,e in product(range(1,65),repeat=2):
        for k in range(-8,9):
            c=d*e*k
            if c%2==0:
                assert c//2%gcd(d,e)==0
    fourths={powr(x,4) for x in G}
    rng=Random(2049)
    cases=[[],[(1,0,0),(0,1,0)]]
    cases += [rng.sample(G,rng.randrange(0,6)) for _ in range(500)]
    strict=0; checks=0
    for base in cases:
        seeds=fourths.union(base)
        d1=normal_powers(seeds,1);d2=normal_powers(seeds,2)
        # All conjugates' doubled logs: lambda(s) plus twice basic brackets.
        rows=[]
        for s in seeds:
            a,b,_=s
            rows += [lam(s),(0,0,2*a%4),(0,0,2*b%4)]
        j=addgen(rows)
        for t in G:
            in2=powr(t,2) in d2
            assert in2 == (lam(t) in j)
            assert not in2 or t in d1
            strict+=int(t in d1 and not in2)
            checks+=1
    assert strict>0
    print(f'PASS: {64*64*17} Smith-coordinate checks; {checks} target checks across {len(cases)} seed sets; {strict} strict reverse failures')

if __name__=='__main__':main()
