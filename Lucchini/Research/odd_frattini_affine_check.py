"""Exact small-module checks of the affine head-multiplicity criterion."""
from itertools import product, permutations


def add(xs):
    result = 0
    for x in xs:
        result ^= x
    return result


def image_minus_identity(t):
    return {t[x] ^ x for x in range(4)}


def check_s3():
    # GL(2,2)=S3, natural module U, End_T(U)=F2.
    # Nonzero points 1,2,3; any permutation is linear.
    matrices = [(0,) + p for p in permutations((1, 2, 3))]
    checks = 0
    for t in matrices:
        if any(t[t[x]] != x for x in range(4)):
            continue  # p-elements only
        b = image_minus_identity(t)
        for e in (1, 2, 3):
            for v in product(range(4), repeat=e):
                # All nonzero T-linear maps U^e -> U are binary sums.
                no_fixed = all(
                    add(v[i] for i in range(e) if (mask >> i) & 1) not in b
                    for mask in range(1, 1 << e)
                )
                # Independently test affine fixed points on every quotient.
                direct = all(
                    not any(t[z] ^ add(v[i] for i in range(e) if (mask >> i) & 1) == z
                            for z in range(4))
                    for mask in range(1, 1 << e)
                )
                assert no_fixed == direct
                if no_fixed:
                    assert (1 << e) <= 4 // len(b)
                checks += 1
    return checks


def mul4(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out


def check_c3():
    # T=C3 acts on U=F4 by multiplication by a primitive element.
    # End_T(U)=F4, not F2. t=1 is the only 2-element.
    checks = 0
    for e in (1, 2, 3):
        for v in product(range(4), repeat=e):
            survives = all(add(mul4(a, x) for a, x in zip(coeff, v)) != 0
                           for coeff in product(range(4), repeat=e) if any(coeff))
            assert survives == (e == 1 and v[0] != 0)
            checks += 1
    return checks


if __name__ == '__main__':
    print('PASS S3 affine checks:', check_s3())
    print('PASS C3 endomorphism-field checks:', check_c3())
