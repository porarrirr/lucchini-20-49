"""Exact arithmetic regression for the pair test; no external dependencies."""
from itertools import product


def d8(a, b):
    i, j = a
    k, l = b
    return ((i + (-1 if j else 1) * k) % 4, j ^ l)


one = ((0, 0), (0, 0), 0)


def mul(a, b):
    x, y, i = a
    u, v, j = b
    if i % 2:
        u, v = v, u
    return d8(x, u), d8(y, v), (i + j) % 4


def power(x, n):
    y = one
    for _ in range(n):
        y = mul(y, x)
    return y


def comm(x, y):
    return mul(mul(x, y), power(mul(y, x), 3))


def check_group():
    z = (0, 0)
    t = (z, z, 1)
    ti = power(t, 3)
    basis = [((0, 1), z, 0), ((1, 1), z, 0),
             (z, (0, 1), 0), (z, (1, 1), 0), (z, z, 2)]
    kernel = list(product(product(range(4), range(2)),
                          product(range(4), range(2)), (0, 2)))
    assert all(power(x, 4) == one for x in kernel)
    assert all(power(mul(x, t), 4) == one for x in [one, *basis])
    assert power(mul(mul(basis[0], basis[3]), t), 4) == ((2, 0), (2, 0), 0)
    conj = {x: mul(mul(t, x), ti) for x in kernel}
    seq = {x: [x, conj[x], x, conj[x]] for x in kernel}
    f = {x: power(mul(x, t), 4) for x in kernel}
    # Here conjugation by t is exactly an involution on K.
    for x, y in product(kernel, repeat=2):
        defect = one
        for i in range(4):
            for j in range(i + 1, 4):
                defect = mul(defect, comm(seq[y][i], seq[x][j]))
        assert defect == comm(mul(y, conj[y]), mul(x, conj[x]))
        assert f[mul(x, y)] == mul(mul(f[x], f[y]), defect)
    print(f"pair/defect regression: {len(kernel)**2} checked kernel pairs")


def gf4(a, b):
    z = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return z ^ (7 if z & 4 else 0)


def image(h, v):
    a, b, c, d = h
    x, y = v & 3, v >> 2
    return (gf4(a, x) ^ gf4(b, y)) | ((gf4(c, x) ^ gf4(d, y)) << 2)


def matrix_square(h):
    return all(image(h, image(h, v)) == v for v in (1, 2, 4, 8))


def check_modules():
    group = [h for h in product(range(4), repeat=4)
             if gf4(h[0], h[3]) ^ gf4(h[1], h[2]) == 1]
    assert len(group) == 60
    involutions = {h for h in group if matrix_square(h)} - {(1, 0, 0, 1)}
    assert len(involutions) == 15
    # Five projective points: representatives (1,0), and (x,1).
    points = [1, 4, 5, 6, 7]

    def normalized(v):
        x, y = v & 3, v >> 2
        return x | 4 if y == 1 else 1 if y == 0 else (
            gf4(x, next(i for i in (1, 2, 3) if gf4(y, i) == 1)) | 4
        )

    def steinberg_columns(h):
        perm = [points.index(normalized(image(h, v))) for v in points]
        # e_i + e_4, i=0,...,3: the first four coordinates encode the vector.
        return [((1 << perm[i]) ^ (1 << perm[4])) & 15 for i in range(4)]

    pairs = list((i, j) for i in range(4) for j in range(i + 1, 4))

    def wedge(v, w):
        return sum((((v >> i & 1) * (w >> j & 1)) ^
                    ((w >> i & 1) * (v >> j & 1))) << k
                   for k, (i, j) in enumerate(pairs))

    for name, columns in [
        ("natural", lambda h: [image(h, 1 << i) for i in range(4)]),
        ("deleted permutation", steinberg_columns),
    ]:
        invariant = set()
        mixed = set()
        for h in group:
            v = columns(h)
            for i, j in pairs:
                invariant.add(wedge(v[i], v[j]) ^ wedge(1 << i, 1 << j))
                if h in involutions:
                    mixed.add(wedge(v[i] ^ (1 << i), v[j] ^ (1 << j)))

        def duals(rows):
            return {b for b in range(64)
                    if all((b & row).bit_count() % 2 == 0 for row in rows)}

        inv_forms, good_forms = duals(invariant), duals(invariant | mixed)
        assert len(inv_forms) == len(good_forms) == (4 if name == "natural" else 2)
        print(f"{name}: invariant alternating forms {len(inv_forms)}, "
              f"after all involution-isotropy constraints {len(good_forms)}")


if __name__ == "__main__":
    check_group()
    check_modules()
