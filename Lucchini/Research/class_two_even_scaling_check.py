"""Exact finite sanity checks for class-two even power scaling; no GAP library search."""
import itertools
import random


def ops(n):
    # Free class-two exponent-(4n) group on two generators.
    # Coordinates a,b mod 4n, c mod 2n (commutator coordinate).
    m, k = 4*n, 2*n
    def mul(x,y):
        a,b,c=x; d,e,f=y
        return ((a+d)%m,(b+e)%m,(c+f+b*d)%k)
    def powr(x,t):
        a,b,c=x
        return (a*t%m,b*t%m,(c*t+b*a*(t*(t-1)//2))%k)
    def comm(x,y):
        return (0,0,(x[1]*y[0]-y[1]*x[0])%k)
    return mul,powr,comm


def closure(n,S):
    mul,powr,comm=ops(n)
    a,b=(1,0,0),(0,1,0)
    # Normal closure of s^n in the class-two group.
    gen=[]
    for s in S:
        h=powr(s,n)
        gen.extend((h,comm(h,a),comm(h,b)))
    seen={(0,0,0)}; todo=list(seen)
    while todo:
        x=todo.pop()
        for g in gen:
            y=mul(x,g)
            if y not in seen:
                seen.add(y); todo.append(y)
    return seen


def main():
    rng=random.Random(2049)
    cases=[[],[(1,0,0),(0,1,0)],[(2,0,0),(0,2,0)],[(1,1,0)],[(0,0,1)]]
    cases.extend([tuple(rng.randrange(-4,5) for _ in range(3)) for _ in range(rng.randrange(1,5))] for _ in range(50))
    targets=list(itertools.product(range(-3,4),repeat=3))
    count=0
    odd_count=0
    for S in cases:
        ref=None
        for n in (2,4,8):
            H=closure(n,S); power=ops(n)[1]
            flags=[power(w,n) in H for w in targets]
            if ref is None: ref=flags
            else:
                assert flags==ref,(S,n)
                count+=len(targets)
        ref=None
        for n in (1,3,5,7):
            H=closure(n,S); power=ops(n)[1]
            flags=[power(w,n) in H for w in targets]
            if ref is None: ref=flags
            else:
                assert flags==ref,(S,n)
                odd_count+=len(targets)
    S=[(1,0,0),(0,1,0)]
    # a*b=(1,1,0), with this multiplication convention.
    w=(1,1,0)
    assert ops(1)[1](w,1) in closure(1,S)
    assert ops(2)[1](w,2) not in closure(2,S)
    print(f'PASS: {len(cases)} marked relator sets, {len(targets)} targets, {count} exact even-scaling and {odd_count} odd-scaling comparisons; n=1 boundary counterexample verified.')

if __name__=='__main__': main()
