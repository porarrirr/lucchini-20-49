"""Exact check of the p=t=3 local algebra-group boundary model.

No GAP library coverage; enumerates only the 3^9 vectors of W=(F_3^3)^3.
The paper argument proves the lift identity for the entire kernel.
"""
from itertools import permutations, product


def sign(s):
    return (-1) ** sum(s[i] > s[j] for i in range(3) for j in range(i + 1, 3))


def det(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    ) % 3


def main():
    perms = list(permutations(range(3)))
    nonzero = 0
    for w in product(range(3), repeat=9):
        # The six nonzero coefficients of lambda on the degree-three tensor.
        cubic = sum(
            sign(s) * w[s[0]] * w[3 + s[1]] * w[6 + s[2]]
            for s in perms
        ) % 3
        assert cubic == det(w[:3], w[3:6], w[6:])
        nonzero += bool(cubic)
    assert nonzero == (27 - 1) * (27 - 3) * (27 - 9)
    print("All", 3**9, "vectors checked; nonzero cubes:", nonzero)


if __name__ == "__main__":
    main()
