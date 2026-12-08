"""Small exact group-algebra checks for the off-base norm lemma.
No GAP or group-library coverage is asserted. Python standard library only.
"""
from itertools import product
import platform


def check(p, transvection):
    # W=F_p^2; h(x,y)=(x+y,y) or identity. All (w,h) have order p
    # for odd p, since sum_{i=0}^{p-1} h^i=0.
    points = list(product(range(p), repeat=3))
    index = {x: i for i, x in enumerate(points)}
    n = len(points)
    identity = (0, 0, 0)

    def mul(a, b):
        x, y, i = a
        u, v, j = b
        return ((x + u + transvection*i*v) % p, (y + v) % p, (i+j) % p)

    def norm(q):
        out, a = [], identity
        for _ in range(p):
            out.append(a)
            a = mul(a, q)
        assert a == identity
        return out

    basis = {}

    def reduce(v, insert=False):
        while v:
            i = min(v)
            c = v[i]
            if i not in basis:
                if insert:
                    inv = pow(c, -1, p)
                    basis[i] = {j: a*inv % p for j, a in v.items()}
                return False
            for j, a in basis[i].items():
                b = (v.get(j, 0)-c*a) % p
                if b:
                    v[j] = b
                else:
                    v.pop(j, None)
        return True

    # Left translates suffice: the set {(w,h)} is conjugation-stable.
    for x, y in product(range(p), repeat=2):
        support = norm((x, y, 1))
        for a in points:
            reduce({index[mul(a, b)]: 1 for b in support}, insert=True)
    # Test all base norms (identity norm is zero in characteristic p).
    for x, y in product(range(p), repeat=2):
        if (x, y) != (0, 0):
            assert reduce({index[b]: 1 for b in norm((x, y, 0))})
    print(f'p={p}, transvection={transvection}, |P|={n}, ideal rank={len(basis)}, {p*p-1} nonzero base norms in ideal')


if __name__ == '__main__':
    print('Python', platform.python_version())
    for p in (3, 5):
        for transvection in (0, 1):
            check(p, transvection)
