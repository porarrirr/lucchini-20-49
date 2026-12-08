"""Exact GF(4) controls for the central-image norm polarization lemma."""
from itertools import product
from center_composition_check import fm, trace, va, mv, H, V, W, Wbasis, I


def det(a,b):return fm(a[0],b[1])^fm(a[1],b[0])
def B(c,w,u):
    return trace(fm(c[0],det(w[0],u[0]))^fm(c[1],det(w[0],u[1]))^
                 fm(c[2],det(w[1],u[0]))^fm(c[3],det(w[1],u[1])))
def add(w,u):return (va(w[0],u[0]),va(w[1],u[1]))
Hs=[h for h in H if h!=I and all(mv(h,mv(h,v))==v for v in V)]
assert len(Hs)==15
survive=0; fail=0
for c in product(range(4),repeat=4):
    # H-invariance by the determinant identity. Check every pair of basis
    # vectors for every involution: this tests the full bilinear polarization.
    ok=True
    for h in Hs:
        for w,u in product(Wbasis,repeat=2):
            hw=add(w,(mv(h,w[0]),mv(h,w[1])))
            hu=add(u,(mv(h,u[0]),mv(h,u[1])))
            lhs=B(c,hw,u)^B(c,hu,w)
            rhs=B(c,hw,u)^B(c,u,hw)
            assert lhs==rhs
            if lhs:ok=False
    if ok:
        survive+=1
        assert all(B(c,w,w)==0 for w in W)
    else:
        fail+=1
        assert any(B(c,w,w) for w in W)
    assert ok==(c[1]==c[2])
print(f'{len(Hs)} involutions, {survive} forms survive polarization, {fail} rejected; all surviving diagonals zero')
