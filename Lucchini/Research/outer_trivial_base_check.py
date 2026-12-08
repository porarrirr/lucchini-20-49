from itertools import product


def pairing(v, w, n):
    return sum(((v >> (2*i)) & (w >> (2*i+1)) & 1) ^
               ((v >> (2*i+1)) & (w >> (2*i)) & 1)
               for i in range(n)) % 2


def apply(cols, v):
    out = 0
    for i, c in enumerate(cols):
        if v >> i & 1:
            out ^= c
    return out


def mixed_test(n):
    d = 2*n
    size = 1 << d
    basis = [1 << i for i in range(d)]
    maps = order_four = killed = 0
    for cols in product(range(1, size), repeat=d):
        if any(pairing(cols[i], cols[j], n) != pairing(basis[i], basis[j], n)
               for i in range(d) for j in range(i)):
            continue
        maps += 1
        a = [apply(cols, v) for v in range(size)]
        a2 = [a[a[v]] for v in range(size)]
        if any(a2[a2[v]] != v for v in range(size)):
            continue
        is_involution = all(a2[v] == v for v in range(size))
        order_four += not is_involution
        all_zero = True
        for v, u in product(range(size), repeat=2):
            vv, uu = [v], [u]
            for _ in range(3):
                vv.append(a[vv[-1]])
                uu.append(a[uu[-1]])
            direct = sum(pairing(vv[i], uu[j], n)
                         for i in range(4) for j in range(i+1, 4)) % 2
            assert direct == pairing(v, uu[1] ^ uu[3], n)
            all_zero &= direct == 0
        assert all_zero == is_involution
        killed += not all_zero
    assert maps == {1: 6, 2: 720}[n]
    assert killed == order_four
    print(f'dim={d}: symplectic maps={maps}, order-four maps={order_four}, rejected={killed}')


def inner_test(n, zorder, diagonal):
    size = 1 << (2*n)
    elements = list(product(range(size), range(zorder)))
    one = (0, 0)
    def mul(x, y):
        v, z = x
        w, t = y
        c = sum((v >> (2*i+1)) & (w >> (2*i)) & 1 for i in range(n))
        c += sum((v >> i) & (w >> i) & 1 for i in range(2*n) if diagonal >> i & 1)
        return v ^ w, (z + t + (zorder//2)*c) % zorder
    def inv(x):
        return next(y for y in elements if mul(x, y) == one)
    assert all(mul(mul(x, x), mul(x, x)) == one for x in elements)
    center = [x for x in elements if all(mul(x, y) == mul(y, x) for y in elements)]
    assert center == [(0, z) for z in range(zorder)]
    inner = set()
    for v in range(size):
        t = (v, 0)
        ti = inv(t)
        inner.add(tuple(mul(mul(t, k), ti) for k in elements))
    central = set()
    for f in range(size):
        central.add(tuple((v, (z + (zorder//2)*((v & f).bit_count()%2)) % zorder)
                          for v, z in elements))
    assert inner == central
    print(f'kernel order={len(elements)}, center={zorder}, diagonal={diagonal}, inner maps={len(inner)}')


if __name__ == '__main__':
    for n in (1, 2):
        mixed_test(n)
        for z in (2, 4):
            for diagonal in (0, 3):
                inner_test(n, z, diagonal)
