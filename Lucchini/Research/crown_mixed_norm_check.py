"""Exact regressions for mixed norm identities; no GAP or group-library search.

The examples below are not extensions of the full SL2(4) crown. They test
collection and the need for the mixed constraints independently of the paper.
"""
from itertools import product, combinations
from functools import lru_cache
import sys


def check_collection(n, separate, mode):
    """Central product of n D8's, or their direct product.

    Coordinates (x,y,z) have x,y in F2^n; z is one bit for the central
    product and n bits for the direct product. Each a_i,b_i is an involution.
    """
    mask = (1 << n) - 1
    zm = mask if separate else 1
    one = (0, 0, 0)

    def c(v):
        return v if separate else v.bit_count() & 1

    def mul(a, b):
        x, y, z = a
        u, v, w = b
        return x ^ u, y ^ v, z ^ w ^ c(y & u)

    def comm(a, b):
        return c((a[0] & b[1]) ^ (a[1] & b[0]))

    def rot(v):
        return ((v << 1) & mask) | (v >> (n - 1))

    def alpha(a):
        x, y, z = a
        if mode == 'rotate':
            return rot(x), rot(y), rot(z) if separate else z
        if mode == 'swap-twist':
            # On D8 x D8: (a,b) -> (phi(b),a), where phi interchanges
            # the two reflection generators. Alpha has order four, T^2=1.
            assert n == 2 and separate
            x, y, z = rot(x), rot(y), rot(z)
            return (x & 2) | (y & 1), (y & 2) | (x & 1), z ^ (x & y & 1)
        if mode == 'swap-one':
            return (x & ~1) | (y & 1), (y & ~1) | (x & 1), z ^ c(x & y & 1)
        raise AssertionError(mode)

    def apply(a, i):
        for _ in range(i):
            a = alpha(a)
        return a

    def T(z):
        return alpha((0, 0, z))[2]

    elems = list(product(range(mask+1), range(mask+1), range(zm+1)))
    seq = {a: [apply(a, i) for i in range(4)] for a in elems}
    assert all(apply(a, 4) == a for a in elems)
    assert all(T(T(z)) == z for z in range(zm+1))

    def prod(xs):
        r = one
        for a in xs:
            r = mul(r, a)
        return r

    F = {a: prod(seq[a]) for a in elems}
    nonzero = 0
    for a, b in product(elems, repeat=2):
        ab = mul(a, b)
        assert alpha(ab) == mul(alpha(a), alpha(b))
        mixed = 0
        for i in range(4):
            for j in range(i+1, 4):
                mixed ^= comm(seq[b][i], seq[a][j])
        assert F[ab] == mul(mul(F[a], F[b]), (0, 0, mixed))
        # Substitute u = alpha(a) into the paper's simplified identity.
        u = alpha(a)
        f0 = comm(b, u)
        f1 = comm(b, alpha(u))
        f2 = comm(b, apply(u, 2))
        assert mixed == (f0 ^ f2 ^ (f0 ^ f1) ^ T(f0 ^ f1))
        if not separate:
            assert mixed == f0 ^ f2
        nonzero += mixed != 0
    print(f'{mode}, n={n}, separate={separate}: {len(elems)**2} pairs, '
          f'{nonzero} nonzero mixed defects')
    if mode in ('rotate', 'swap-twist'):
        assert nonzero > 0

    if mode == 'swap-one':
        # Check lift variation for every x above the nontrivial C2 element,
        # including nonsquare-free x of order eight. K's center is fixed.
        assert all(alpha(alpha(a)) == a for a in elems)
        def emul(a, b):
            k, i = a; l, j = b
            return mul(k, alpha(l) if i else l), i ^ j
        def epow(a, m):
            r = (one, 0)
            for _ in range(m):
                r = emul(r, a)
            return r
        order8 = 0
        for r in elems:
            x = (r, 1)
            x4 = epow(x, 4)
            order8 += x4 != (one, 0)
            for k in elems:
                expected = mul(mul(mul(k,k), mul(alpha(k),alpha(k))),
                               (0,0,comm(k,alpha(k))))
                assert epow(emul((k,0),x),4) == emul((expected,0),x4)
        assert order8 > 0
        print(f'lift variation: {len(elems)**2} pairs, {order8} order-eight lifts')


def check_crown():
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&4:a^=7
        return r
    I=(1,0,0,1);O=(0,0,0,0)
    def mm(a,b):
        x,y,z,w=a;u,v,s,t=b
        return (fm(x,u)^fm(y,s),fm(x,v)^fm(y,t),
                fm(z,u)^fm(w,s),fm(z,v)^fm(w,t))
    def mv(a,v):
        x,y,z,w=a;u,t=v
        return fm(x,u)^fm(y,t),fm(z,u)^fm(w,t)
    def det(a):return fm(a[0],a[3])^fm(a[1],a[2])
    def add(a,b):return tuple(x^y for x,y in zip(a,b))
    def mul(a,b):return add(a[0],mm(a[1],b[0])),mm(a[1],b[1])
    E=(O,I)
    H=[h for h in product(range(4),repeat=4) if det(h)==1]
    W=list(product(range(4),repeat=4))
    assert len(H)==60 and len(W)==256
    lines=[{(fm(a,v[0]),fm(a,v[1])) for a in range(4)}
           for v in [(1,0),(0,1),(1,1),(1,2),(1,3)]]
    us=[{h for h in H if all(mv(h,v)==v for v in L)} for L in lines]
    assert all(len(U)==4 for U in us)
    for U,V in combinations(us,2):
        gens=U|V;seen={I};queue=[I]
        for h in queue:
            for g in gens:
                hg=mm(h,g)
                if hg not in seen:seen.add(hg);queue.append(hg)
        assert seen==set(H)
    def ring_norm(q):
        r=set();p=E
        for _ in range(4):
            r.symmetric_difference_update([p]);p=mul(p,q)
        assert p==E
        return r
    checks=0
    rank1=set()
    for L,U in zip(lines,us):
        row=[w for w in W if (w[0],w[2]) in L and (w[1],w[3]) in L]
        assert len(row)==16
        rank1.update(set(row)-{O})
        for h in U-{I}:
            assert mm(h,h)==I
            image={add(w,mm(h,w)):w for w in W}
            assert set(image)==set(row)
            for s in row:
                q=(image[s],h)
                assert mul(q,q)==(s,I)
                for t in row:
                    qp=mul((t,I),q)
                    assert mul(qp,qp)==(s,I)
                    rhs=set()
                    for a in [E,(s,I)]:
                        for b in [E,(t,I)]:
                            rhs.symmetric_difference_update([mul(mul(a,b),q)])
                    assert ring_norm(q)^ring_norm(qp)==rhs
                    checks+=1
    assert len(rank1)==75
    assert all(det(w)==0 or any(add(s,t)==w for s in rank1 for t in rank1) for w in W)
    print(f'crown: 10 distinct-line generation tests, {checks} norm-difference identities, 75 rank-one matrices')


if __name__=='__main__':
    print('Python',sys.version.split()[0])
    check_collection(4,False,'rotate')
    check_collection(2,True,'swap-twist')
    check_collection(2,False,'swap-one')
    check_crown()
