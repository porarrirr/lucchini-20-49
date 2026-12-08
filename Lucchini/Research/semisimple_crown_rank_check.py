#!/usr/bin/env python3
"""Exhaustive boundary check for Lemma B in semisimple-crown-kernel-cycle.md.

Every rank-three binary map M_2(F_4) -> F_2^3, up to a change of
output basis, must hit every value on the singular matrices.
No external packages; this does not test the group-theoretic claim.
"""
from itertools import combinations


def mul(a, b):
    """Multiplication in F_2[z]/(z^2+z+1)."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 4:
            a ^= 7
        b >>= 1
    return c


def bit_count(value):
    return bin(value).count("1")


def main():
    # Four two-bit entries in row-major order.
    singular = [
        n for n in range(256)
        if mul(n & 3, (n >> 6) & 3)
        == mul((n >> 2) & 3, (n >> 4) & 3)
    ]
    assert len(singular) == 76
    count = 0
    # Enumerate exactly the RREF bases of all 3-dimensional row spaces.
    for piv in combinations(range(8), 3):
        free = [
            (i, j) for i, p in enumerate(piv)
            for j in range(p + 1, 8) if j not in piv
        ]
        for mask in range(1 << len(free)):
            rows = [1 << p for p in piv]
            for b, (i, j) in enumerate(free):
                if (mask >> b) & 1:
                    rows[i] |= 1 << j
            a, b, c = rows
            seen = 0
            for n in singular:
                o = (
                    (bit_count(a & n) & 1)
                    | ((bit_count(b & n) & 1) << 1)
                    | ((bit_count(c & n) & 1) << 2)
                )
                seen |= 1 << o
                if seen == 255:
                    break
            assert seen == 255, (rows, seen)
            count += 1
    assert count == 97155
    # Over F2, the fiber of the map forgetting entry (1,2) above I is
    # {I, I+E12}; both are invertible, so the field restriction is real.
    assert all(
        ((n & 1) * ((n >> 3) & 1))
        ^ (((n >> 1) & 1) * ((n >> 2) & 1))
        for n in (0b1001, 0b1011)
    )
    print(f"{len(singular)} singular matrices; {count} row spaces passed")
    print("F2 exception: I and I+E12 both invertible")


if __name__ == "__main__":
    main()
