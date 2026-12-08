"""Exact F4 checks for the ASL2(4) crown; no group-extension enumeration."""
from itertools import product
import platform


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 4:
            x ^= 7  # X^2+X+1
    return z


def add(u, v):
    return tuple(a ^ b for a, b in zip(u, v))


def det(u, v):
    return mul(u[0], v[1]) ^ mul(u[1], v[0])


def act(h, v):
    a, b, c, d = h
    return (mul(a, v[0]) ^ mul(b, v[1]), mul(c, v[0]) ^ mul(d, v[1]))


def mm(h, j):
    a, c = act(h, (j[0], j[2]))
    b, d = act(h, (j[1], j[3]))
    return a, b, c, d


def f(lam, x):
    return (lam & x).bit_count() % 2


def main():
    V = list(product(range(4), repeat=2))
    W = list(product(V, repeat=2))
    I = (1, 0, 0, 1)
    H = [h for h in product(range(4), repeat=4) if det((h[0], h[2]), (h[1], h[3])) == 1]
    involutions = [h for h in H if h != I and mm(h, h) == I]
    deficient = {w for w in W if det(*w) == 0}
    union = set()
    for h in involutions:
        image = {add(v, act(h, v)) for v in V}
        assert len(image) == 4
        union.update(product(image, repeat=2))
    assert union == deficient
    for h in H:
        assert all(det(act(h, u), act(h, v)) == det(u, v) for u, v in W)
    for lam in (1, 2, 3):
        q = {w: f(lam, det(*w)) for w in W}
        for u in W:
            polar = []
            for v in W:
                uv = (add(u[0], v[0]), add(u[1], v[1]))
                b = f(lam, det(u[0], v[1]) ^ det(v[0], u[1]))
                assert q[uv] ^ q[u] ^ q[v] == b
                polar.append(b)
            assert any(polar) == (u != ((0, 0), (0, 0)))
    gl_orders = [__import__('math').prod(2**d - 2**i for i in range(d)) for d in (1, 2, 3)]
    assert all(n % 5 for n in gl_orders)
    print('Python', platform.python_version())
    print(f'SL2(4): {len(H)} matrices; {len(involutions)} involutions')
    print(f'W: {len(W)} vectors; dependent: {len(deficient)}; full rank: {len(W)-len(deficient)}')
    print('All dependent vectors covered by (1+h)W; determinant invariance and all 3 nonzero F2 functionals checked.')
    print(f'Polar identities tested: {3*len(W)**2}; all 3 polars nondegenerate.')
    print('GL(d,2) orders, d=1,2,3:', gl_orders)


if __name__ == '__main__':
    main()
