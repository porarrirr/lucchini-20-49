"""Exact small-group checks of the central-shift identity (not a proof of 20.49)."""
from itertools import product
from random import Random


def check_group(elements, mul, identity, inv, power, bad, t, m):
    def d(x):
        return mul(mul(mul(inv(t), x), t), inv(x))
    def delta(x):
        return power(d(x), m // 2)
    assert power(t, m) == identity
    for x in elements:
        assert power(mul(t, x), m) == mul(delta(x), power(x, m))
    for x, y in product(elements, repeat=2):
        assert delta(mul(x,y)) == mul(delta(x), mul(mul(x,delta(y)),inv(x)))
    for x in bad:
        assert power(x,m) == identity and power(mul(t,x),m) == identity
        assert delta(x) == identity
    generated={identity}; todo=[identity]
    while todo:
        x=todo.pop()
        for y in bad:
            z=mul(x,y)
            if z not in generated: generated.add(z); todo.append(z)
    assert all(delta(x)==identity for x in generated)
    return len(elements),len(elements)**2,len(generated),sum(delta(x)!=identity for x in elements)


def dihedral():
    # D16, M=<r^2>, P/M elementary abelian, t=s. The nonzero
    # shift for r shows the bad-generator assumption cannot be dropped.
    elems=list(product(range(8),range(2)))
    def mul(x,y): return ((x[0]+(-1)**x[1]*y[0])%8,x[1]^y[1])
    def inv(x): return ((-(-1)**x[1]*x[0])%8,x[1])
    def powr(x,n):
        a=(0,0)
        for _ in range(n): a=mul(a,x)
        return a
    out=check_group(elems,mul,(0,0),inv,powr,[(0,1),(2,0)],(0,1),4)
    assert out[-1]>0 and powr((1,0),4)!=(0,0)
    return out



def central_square_outside_kernel():
    # D16 x C4, M=<r^2> x 1. The extra C4 coordinate permits
    # squares outside M, but all squares still centralize M.
    elems=list(product(range(8),range(2),range(4)))
    identity=(0,0,0)
    def mul(x,y): return ((x[0]+(-1)**x[1]*y[0])%8,x[1]^y[1],(x[2]+y[2])%4)
    def inv(x): return ((-(-1)**x[1]*x[0])%8,x[1],(-x[2])%4)
    def powr(x,n):
        a=identity
        for _ in range(n): a=mul(a,x)
        return a
    assert powr((0,0,1),2)==(0,0,2)
    return check_group(elems,mul,identity,inv,powr,[(0,1,0),(2,0,0),(0,0,1)],(0,1,0),4)


def semidirect(seed=2049):
    # Commuting diagonal sign actions on M=(Z/8)^2, E=C2^3.
    # Several nontrivial cocycles arise from conjugation by a kernel
    # translate of the central-factor lift. Check both m=4 and m=8
    # where valid; no claim of exhaustive group-library coverage.
    rng=Random(seed)
    totals=[0,0,0,0]; runs=0; full=0
    for modulus in (4,8):
        for _ in range(3):
            masks=[rng.randrange(8),rng.randrange(8)]
            def signs(w): return tuple((-1)**((w&mask).bit_count()%2) for mask in masks)
            def mul(x,y):
                s=signs(x[2]); return ((x[0]+s[0]*y[0])%modulus,(x[1]+s[1]*y[1])%modulus,x[2]^y[2])
            identity=(0,0,0)
            def inv(x):
                s=signs(x[2]); return ((-s[0]*x[0])%modulus,(-s[1]*x[1])%modulus,x[2])
            def powr(x,n):
                a=identity
                while n:
                    if n&1: a=mul(a,x)
                    x=mul(x,x); n//=2
                return a
            elems=list(product(range(modulus),range(modulus),range(8)))
            m=modulus
            candidates=[(i,j,4) for i,j in product(range(modulus),repeat=2) if powr((i,j,4),m)==identity]
            t=rng.choice(candidates)
            bad=[x for x in elems if x[2] in (0,1,2,4,5,6) and powr(x,m)==identity and powr(mul(t,x),m)==identity]
            out=check_group(elems,mul,identity,inv,powr,bad,t,m)
            totals=[a+b for a,b in zip(totals,out)]; runs+=1; full+=out[2]==len(elems)
    return runs,full,totals


if __name__=='__main__':
    print('D16 (elements, cocycle pairs, generated, nonzero shifts):',dihedral())
    print('D16 x C4:',central_square_outside_kernel())
    print('Semidirect (runs, full generation, totals):',semidirect())
    print('PASS')
