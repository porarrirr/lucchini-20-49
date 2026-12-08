"""Independent finite rank tests of the augmented compression criterion.
No external packages; Python 3.10+. Not a replay of crown certificates.
"""
from itertools import product
from random import Random


def reduce(x, rows):
    for i in sorted(rows, reverse=True):
        if x >> i & 1:
            x ^= rows[i]
    return x


def insert(x, rows):
    x = reduce(x, rows)
    if x:
        rows[x.bit_length()-1] = x


def multiply(a, b, n):
    # Independent model: Z/4 generator exponents, F2 commutators.
    u, z = a; v, t = b
    for k, (i, j) in enumerate((i,j) for j in range(n) for i in range(j)):
        z ^= ((u[j]*v[i]) & 1) << k
    return tuple((x+y)%4 for x,y in zip(u,v)), z^t


def actual_normal(rel, n):
    unit = ((0,)*n,0)
    gens = [(tuple(int(i==j) for i in range(n)),0) for j in range(n)]
    def mul(a,b): return multiply(a,b,n)
    inverse = [mul(mul(g,g),g) for g in gens]
    # Explicit conjugation closure followed by explicit group closure.
    conj = set(rel); queue = list(conj)
    for a in queue:
        for g,h in zip(gens,inverse):
            b = mul(mul(g,a),h)
            if b not in conj:
                conj.add(b); queue.append(b)
    group = {unit}; queue = [unit]
    for a in queue:
        for b in conj:
            c = mul(a,b)
            if c not in group:
                group.add(c); queue.append(c)
    return group


def parity(a):
    return sum((x&1)<<i for i,x in enumerate(a[0]))


def criterion(rel,n):
    D={}
    for a in rel: insert(parity(a),D)
    free=[i for i in range(n) if i not in D]
    d=len(free)
    def project(a):
        r=reduce(a,D)
        return sum(((r>>i)&1)<<j for j,i in enumerate(free))
    images=[project(1<<i) for i in range(n)]
    def c(u,v):
        out=u&v
        for k,(i,j) in enumerate((i,j) for j in range(d) for i in range(j)):
            out ^= (((u>>j)&1)*((v>>i)&1)) << (d+k)
        return out
    def image(a):
        u,z=a; v=t=0
        for i,e in enumerate(u):
            for _ in range(e):
                t ^= c(v,images[i]); v ^= images[i]
        for k,(i,j) in enumerate((i,j) for j in range(n) for i in range(j)):
            if z>>k&1:
                t ^= c(images[i],images[j])^c(images[j],images[i])
        return v,t
    rows={}
    for a in rel:
        v,z=image(a); assert v==0
        insert(parity(a)|(z<<n),rows)
    def member(a):
        v,z=image(a)
        return v==0 and reduce(parity(a)|(z<<n),rows)==0
    return member


def elements(n):
    return list(product(product(range(4),repeat=n),range(1<<(n*(n-1)//2))))


def main():
    rng=Random(2049)
    cases=checks=0
    for n in (1,2,3):
        E=elements(n)
        lists=[[],*([a] for a in E)] if n<3 else [[]]
        if n==2: lists += [list(p) for p in product(E,repeat=2)]
        if n==3: lists += [rng.sample(E,rng.randrange(1,7)) for _ in range(40)]
        for rel in lists:
            normal=actual_normal(rel,n); member=criterion(rel,n)
            for a in E:
                assert member(a)==(a in normal),(n,rel,a)
                checks+=1
            cases+=1
    print(f'PASS {cases} relation systems, {checks} exhaustive target decisions')

if __name__=='__main__': main()
