"""Exact element-order check for small PΓL(2,q), Python standard library only."""
from collections import defaultdict
from itertools import product
from math import gcd, lcm

# Monic irreducible polynomials, coefficients low degree first.
FIELDS = [(2,(1,1,1)),(5,(0,1)),(7,(0,1)),(2,(1,1,0,1)),
          (3,(1,0,1)),(11,(0,1)),(13,(0,1)),(2,(1,1,0,0,1)),
          (5,(2,0,1)),(3,(2,2,0,1))]

def primes(n):
    out=[]; p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p+=1
    return out+([n] if n>1 else [])

def ppart(n,p):
    v=1
    while n%p==0: n//=p; v*=p
    return v

def check(r, poly):
    f=len(poly)-1; q=r**f
    digits=[[(a//r**i)%r for i in range(f)] for a in range(q)]
    def encode(a): return sum((v%r)*r**i for i,v in enumerate(a))
    def mul(a,b):
        tmp=[0]*(2*f-1)
        for i,x in enumerate(digits[a]):
            for j,y in enumerate(digits[b]): tmp[i+j]+=x*y
        for i in range(2*f-2,f-1,-1):
            for j in range(f): tmp[i-f+j]-=tmp[i]*poly[j]
        return encode(tmp[:f])
    A=[[encode([x+y for x,y in zip(digits[a],digits[b])]) for b in range(q)] for a in range(q)]
    B=[[mul(a,b) for b in range(q)] for a in range(q)]
    neg=[encode([-x for x in d]) for d in digits]
    inv=[0]+[next(b for b in range(1,q) if B[a][b]==1) for a in range(1,q)]
    sq={B[a][a] for a in range(1,q)}
    def powr(a,n):
        x=1
        while n:
            if n&1:x=B[x][a]
            a=B[a][a]; n//=2
        return x
    fs=[[powr(a,r**j) for a in range(q)] for j in range(f)]
    # Normalize projective matrices by the first nonzero entry.
    spectra=defaultdict(set); counts=defaultdict(int)
    for k in range(4):
        for rest in product(range(q),repeat=3-k):
            a,b,c,d=(0,)*k+(1,)+rest
            det=A[B[a][d]][neg[B[b][c]]]
            if not det: continue
            sign=int(det not in sq)
            for j,F in enumerate(fs):
                perm=[]
                for x in F:
                    den=A[B[c][x]][d]
                    perm.append(B[A[B[a][x]][b]][inv[den]] if den else q)
                perm.append(B[a][inv[c]] if c else q)
                seen=set(); order=1
                for x in range(q+1):
                    if x in seen:continue
                    z=x; length=0
                    while z not in seen:
                        seen.add(z); z=perm[z]; length+=1
                    assert z==x
                    order=lcm(order,length)
                spectra[sign,j].add(order); counts[sign,j]+=1
    assert sum(counts.values())==f*q*(q*q-1)
    d=gcd(2,q-1); assert set(counts.values())=={q*(q*q-1)//d}
    checked=0
    for p in primes(q*(q*q-1)//d):
        e=max(n for n in spectra[0,0] if ppart(n,p)==n)
        for (sign,j),orders in spectra.items():
            m=f//gcd(f,j); outer_order=lcm(2 if sign else 1,m)
            if ppart(outer_order,p)!=outer_order: continue
            actual=max(n for n in orders if ppart(n,p)==n)
            if p==r: expected=e*m
            elif p==2: expected=e*(2 if sign else 1)
            else: expected=max(e,m)
            assert actual==expected,(q,p,sign,j,actual,expected)
            checked+=1
    print(f'q={q}: {sum(counts.values())} elements; {checked} prime/coset checks passed')
    return sum(counts.values()),checked

if __name__=='__main__':
    totals=[check(*field) for field in FIELDS]
    print('total:',sum(x for x,y in totals),'elements;',sum(y for x,y in totals),'prime/coset checks')
