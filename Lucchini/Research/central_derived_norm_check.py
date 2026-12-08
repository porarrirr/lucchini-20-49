"""Exact controls for the central-derived mixed norm identity.
Not a global crown or GAP library search.
"""
from itertools import product
from random import Random


def check_weights():
    for b in range(2, 13):
        m = 2**b
        t = m//4
        coeff = [sum(m-d for d in range(1,m) if d%4==r) % (2*t)
                 for r in range(4)]
        assert coeff == [0,t,0,t]


def check_heisenberg(n):
    # H(Z/n): x^a y^b z^c; [x,y]=z; exp divides 2n.
    m, t = 2*n, n//2
    E = (0,0,0)
    elems = list(product(range(n), repeat=3))
    def mul(x,y):
        a,b,c=x; d,e,f=y
        return ((a+d)%n,(b+e)%n,(c+f-b*d)%n)
    def inv(x):
        a,b,c=x
        return (-a%n,-b%n,(-c-a*b)%n)
    def pow_(x,k):
        r=E
        for _ in range(k): r=mul(r,x)
        return r
    def bracket(x,y):
        return (x[0]*y[1]-x[1]*y[0])%n
    def rot(x):
        a,b,c=x
        return (-b%n,a,(c+a*b)%n)
    def neg(x):
        a,b,c=x
        return (-a%n,-b%n,c)
    def norm(x,alpha,length):
        r=E
        for _ in range(length):
            r=mul(r,x); x=alpha(x)
        return r
    rng=Random(2049+n)
    pairs=list(product(elems,repeat=2)) if n<=4 else [tuple(rng.choices(elems,k=2)) for _ in range(4096)]
    assert all(pow_(x,m)==E for x in elems)
    for alpha in (lambda x:x,rot,neg):
        norms={x:norm(x,alpha,m) for x in elems}
        for k,l in pairs:
            assert alpha(mul(k,l))==mul(alpha(k),alpha(l))
            assert bracket(alpha(k),alpha(l))==bracket(k,l)
            delta=mul(norms[mul(k,l)],inv(mul(norms[k],norms[l])))
            rhs=t*(bracket(alpha(k),l)+bracket(alpha(alpha(alpha(k))),l))%n
            assert delta==(0,0,rhs)
        if all(v==E for v in norms.values()):
            assert all(t*bracket(mul(alpha(alpha(k)),inv(k)),l)%n==0 for k,l in pairs)
    # A coset of an element x with x^2=z^s and inversion on the two
    # noncentral coordinates. This checks the lift formula even if x^2!=1.
    for k in elems:
        for s in range(n):
            x2=(0,0,s)
            lhs=pow_(mul(mul(k,neg(k)),x2),n)
            rhs=mul(mul(pow_(k,n),pow_(neg(k),n)),pow_(x2,n))
            assert lhs==rhs
    # Inner action, x^2=u^2: tests the noncommuting x^2 collection term.
    for u,k in pairs:
        alpha_k=mul(mul(u,k),inv(u)); x2=mul(u,u)
        lhs=pow_(mul(mul(k,alpha_k),x2),n)
        rhs=mul(mul(pow_(k,n),pow_(alpha_k,n)),pow_(x2,n))
        assert lhs==rhs
    # At the larger bound 4n the rotational norm vanishes but rot^2
    # need not act trivially modulo Z(K), so Z_t cannot be replaced by Z.
    assert all(norm(k,rot,4*n)==E for k in elems)
    if n>2:
        k=(1,0,0); l=(0,1,0)
        assert bracket(mul(rot(rot(k)),inv(k)),l)!=0
    print(f'n={n}: {3*len(pairs)} mixed defects, {len(elems)*n+len(pairs)} lift checks')


if __name__=='__main__':
    check_weights()
    for n in (2,4,8): check_heisenberg(n)
    print('PASS: weights, mixed norms, lift identities, sharpness control')
