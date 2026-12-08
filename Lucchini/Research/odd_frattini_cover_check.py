from itertools import product
from math import prod


def val(n, r):
    k = 0
    while n % r == 0:
        n //= r
        k += 1
    return k


def gl_val(d, r):
    return sum(val(2**i - 1, r) for i in range(1, d + 1))


def mul(a, b, m):
    x,y,z,w=a; u,v,s,t=b
    return ((x*u+y*s)%m,(x*v+y*t)%m,(z*u+w*s)%m,(z*v+w*t)%m)


def det(a,m):
    x,y,z,w=a
    return (x*w-y*z)%m


def power(a,n,m):
    b=(1,0,0,1)
    for _ in range(n): b=mul(b,a,m)
    return b


def inv(a,m):
    x,y,z,w=a
    assert det(a,m)==1
    return (w,(-y)%m,(-z)%m,x)


def span_rank(vs):
    basis={}
    for v in vs:
        v=list(v)
        for i in range(3):
            if not v[i]: continue
            if i in basis:
                v=[(x-v[i]*y)%5 for x,y in zip(v,basis[i])]
            else:
                v=[x*pow(v[i],-1,5)%5 for x in v]
                basis[i]=v
                break
    return len(basis)


def main():
    assert gl_val(9,3)==5 and gl_val(15,5)==3
    assert prod(3**i-1 for i in range(1,4))%5!=0
    # Every determinant-one lift of [[1,1],[0,1]] has fifth power I+5N.
    u=(1,1,0,1)
    lifts=[tuple(x+5*y for x,y in zip(u,v)) for v in product(range(5),repeat=4)]
    lifts=[a for a in lifts if det(a,25)==1]
    assert len(lifts)==125
    for a in lifts:
        assert power(a,5,25)==(1,5,0,1)
        assert power(a,25,25)==(1,0,0,1)
    # Every nonzero trace-zero matrix generates the full adjoint module.
    sl=[a for a in product(range(5),repeat=4) if det(a,5)==1]
    assert len(sl)==120
    for a,b,c in product(range(5),repeat=3):
        if (a,b,c)==(0,0,0): continue
        x=(a,b,c,-a%5)
        orbit=[mul(mul(h,x,5),inv(h,5),5)[:3] for h in sl]
        assert span_rank(orbit)==3
    # explicit abelianization of C3^4 semidirect C3: cyclic permutation
    # of the first three coordinates. (sigma-1) image dimension 2.
    diffs={((v[2]-v[0])%3,(v[0]-v[1])%3,(v[1]-v[2])%3,0) for v in product(range(3),repeat=4)}
    assert len(diffs)==9
    print('125 lifts; 124 adjoint vectors x 120 matrices; 81 Sylow base vectors; GL valuations verified')
    print('r=3 lower bound:',2**20*81*60)
    print('r=5 lower bound:',2**26*125*60)


if __name__=='__main__': main()
