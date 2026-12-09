"""Exact GF(4) checks for the transvection norm argument; not a group search."""
from itertools import product


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out


def power(a, n):
    out = 1
    for _ in range(n):
        out = mul(out, a)
    return out


def det(a, b, c, d):
    return mul(a, d) ^ mul(b, c)


def rank(matrix):
    matrix = [list(row) for row in matrix]
    r = 0
    for j in range(len(matrix[0])):
        i = next((i for i in range(r, len(matrix)) if matrix[i][j]), None)
        if i is None:
            continue
        matrix[r], matrix[i] = matrix[i], matrix[r]
        inverse = power(matrix[r][j], 2)
        matrix[r] = [mul(x, inverse) for x in matrix[r]]
        for i in range(len(matrix)):
            if i != r:
                c = matrix[i][j]
                matrix[i] = [x ^ mul(c, y) for x, y in zip(matrix[i], matrix[r])]
        r += 1
        if r == len(matrix):
            break
    return r


def act(h, w):
    a, b, c, d = h  # row-major matrix
    x, y, z, t = w  # two column vectors
    return (mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y),
            mul(a, z) ^ mul(b, t), mul(c, z) ^ mul(d, t))


def main():
    vectors = list(product(range(4), repeat=4))
    identity = (1, 0, 0, 1)
    hgroup = [h for h in vectors if det(*h) == 1]
    involutions = [h for h in hgroup if h != identity
                   and act(h, (h[0], h[2], h[1], h[3])) == identity]
    bad = {w for w in vectors if det(*w) == 0}
    covered = {tuple(x ^ y for x, y in zip(w, act(h, w)))
               for h in involutions for w in vectors}
    assert covered == bad
    assert len(hgroup) == 60 and len(involutions) == 15 and len(bad) == 76
    for h in involutions:
        for w in vectors:
            hw = act(h, w)
            assert det(*hw) == det(*w)
            assert det(*(a ^ b for a, b in zip(w, hw))) == 0
    for k in range(2, 18):
        n = 2 ** (k - 1)
        r = n // 2
        matrix = [[power(lam, e % 3) for e in (n, 3*r, 2*n)]
                  for lam in (1, 2, 3)]
        assert rank(matrix) == 3
    print("GF(4):", len(hgroup), "SL2 elements,", len(involutions),
          "involutions,", len(covered), "rank-deficient vectors covered")
    print("Verified 3840 involution/vector pairs and 16 scalar interpolation matrices.")


if __name__ == "__main__":
    main()
