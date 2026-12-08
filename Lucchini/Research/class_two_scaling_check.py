"""Sanity-check the class-two scaling identity; not a crown membership test."""
from itertools import product
from random import Random

# Free nilpotent group of class 2 on three generators.
# (a,c) means g0^a0 g1^a1 g2^a2 times central commutators.
PAIRS = ((1, 0), (2, 0), (2, 1))
ONE = ((0, 0, 0), (0, 0, 0))


def mul(u, v):
    a, c = u
    b, d = v
    return (tuple(x+y for x,y in zip(a,b)),
            tuple(c[l]+d[l]+a[i]*b[j] for l,(i,j) in enumerate(PAIRS)))


def inv(u):
    a, c = u
    return (tuple(-x for x in a),
            tuple(-c[l]+a[i]*a[j] for l,(i,j) in enumerate(PAIRS)))


def power(u, n):
    if n < 0:
        u, n = inv(u), -n
    v = ONE
    for _ in range(n):
        v = mul(v, u)
    return v


def comm(u,v):
    return mul(mul(mul(inv(u),inv(v)),u),v)


def group_product(xs):
    v = ONE
    for x in xs:
        v = mul(v,x)
    return v


def main():
    rng = Random(2049)
    count = 0
    for _ in range(100):
        bs = [(tuple(rng.randint(-3,3) for _ in range(3)),
               tuple(rng.randint(-3,3) for _ in range(3))) for _ in range(4)]
        ns = [rng.randint(-3,3) for _ in bs]
        for s,k in product((1,2,3,4,5,8),range(1,8)):
            if s*(k-1)%2:
                continue
            y = group_product(power(b,s*n) for b,n in zip(bs,ns))
            p = group_product(power(b,s*k*n) for b,n in zip(bs,ns))
            es = [s*s*(k-1)*ns[i]*ns[j]//2
                  for i in range(len(bs)) for j in range(i+1,len(bs))]
            assert all(e%s == 0 for e in es)
            c = group_product(power(comm(bs[j],bs[i]),e)
                              for (i,j),e in zip(((i,j) for i in range(len(bs))
                                                  for j in range(i+1,len(bs))),es))
            assert c[0] == ONE[0]
            assert power(y,k) == mul(p,power(c,k))
            assert power(mul(y,inv(c)),k) == p
            count += 1
    # Mod-2 rank-two quotient is D8. Images of a,b (and all conjugates)
    # are involutions, but (ab)^2 is nontrivial. Scaling from s=1 to 2
    # fails without the parity hypothesis even in a torsion-free source.
    def dmul(u,v):
        a,b,c = u
        d,e,f = v
        return (a^d,b^e,c^f^(b&d))
    a,b,one = (1,0,0),(0,1,0),(0,0,0)
    assert dmul(a,a)==dmul(b,b)==one
    t=dmul(a,b)
    assert dmul(t,t)==(0,0,1)
    print(f'PASS: {count} class-two collection identities; D8 parity obstruction')


if __name__ == '__main__':
    main()
