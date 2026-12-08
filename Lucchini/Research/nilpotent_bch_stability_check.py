from collections import deque
from random import Random
from math import comb

ZERO = (0,)*6
GEN = tuple(tuple(int(i==j) for i in range(6)) for j in range(3))

def mul(x,y,M):
    a,b,c,d,e,f=x; A,B,C,D,E,F=y
    return tuple(z%M for z in (a+A,b+B,c+C,d+D+a*B,e+E+b*C,f+F+a*E+d*C))

def power(x,n,M):
    a,b,c,d,e,f=x; u=comb(n,2); v=comb(n,3)
    return tuple(z%M for z in (n*a,n*b,n*c,n*d+u*a*b,n*e+u*b*c,n*f+u*(a*e+d*c)+v*a*b*c))

def conj(x,g,M):
    return mul(mul(g,x,M),power(g,M-1,M),M)  # g is an elementary transvection of order M

def log2(x):
    a,b,c,d,e,f=x
    return tuple(z%4 for z in (2*a,2*b,2*c,2*d-a*b,2*e-b*c,2*f-a*e-d*c+6*a*b*c))

def normalized(x,n):
    a,b,c,d,e,f=x
    numer=(2*a,2*b,2*c,2*d-a*b,2*e-b*c,2*f-a*e-d*c)
    assert all(z%n==0 for z in numer) and (2*a*b*c)%n==0
    out=[(z//n)%4 for z in numer]; out[-1]=(out[-1]+3*(2*a*b*c//n))%4
    return tuple(out)

def reach(seed,operations):
    seen={seed}; q=deque([seed])
    while q:
        x=q.popleft()
        for op in operations:
            y=op(x)
            if y not in seen: seen.add(y); q.append(y)
    return seen

def add(x,y): return tuple((a+b)%4 for a,b in zip(x,y))

def run():
    rng=Random(2049); cases=0; visited=0; witnesses=0
    seeds_cases=[[(1,1,1,0,0,0)],[(1,0,0,0,0,0),(0,1,1,0,0,0)],list(GEN)]
    seeds_cases += [[tuple(rng.randrange(8) for _ in range(6)) for j in range(1+i%3)] for i in range(24)]
    for seeds in seeds_cases:
        # The additive Z/4-span of twice the logs of all conjugates.
        v=[log2(s) for s in seeds]
        lattice=reach(ZERO,[lambda x,y=y:add(x,y) for y in v]+[lambda x,g=g:conj(x,g,4) for g in GEN])
        for n in (8,16,32):
            M=2*n; ps=[power(s,n,M) for s in seeds]
            group=reach(ZERO,[lambda x,y=y:mul(x,y,M) for y in ps]+[lambda x,g=g:conj(x,g,M) for g in GEN])
            coords={normalized(x,n) for x in group}
            assert len(coords)==len(group) and coords==lattice,(seeds,n,len(coords),len(lattice))
            for _ in range(40):
                t=tuple(rng.randrange(8) for _ in range(6))
                tn=power(t,n,M)
                assert normalized(tn,n)==log2(t)
                assert (tn in group)==(log2(t) in lattice)
                witnesses+=1
            cases+=1; visited+=len(group)
    print(f'PASS: {cases} finite normal-closure/lattice comparisons; {visited} subgroup elements visited; {witnesses} witness tests')

if __name__=='__main__': run()
