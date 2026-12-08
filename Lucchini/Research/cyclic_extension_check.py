"""Exact normalized cocycle rank test for a last elementary-abelian kernel.

Run python3 Lucchini/Research/cyclic_extension_check.py for small certificates.
Inputs to analyze: finite group multiplication table (identity 0), a left
F_p-module (one action matrix per element), m=p^b, b>=1, the IDs of forbidden
elements, and a selected allowed element of exact order m. The caller is
responsible for supplying a group and a genuine module and for the choice of
forbidden elements. This small-instance implementation is cubic in |T| before
elimination, not intended for the entire 960-element crown.
"""

import json


class RowSpace:
    def __init__(self, p):
        self.p = p
        self.pivots = {}

    def reduce(self, row):
        row = {i: c % self.p for i, c in row.items() if c % self.p}
        for i in sorted(self.pivots):
            factor = row.get(i, 0)
            if factor:
                for j, a in self.pivots[i].items():
                    v = (row.get(j, 0) - factor * a) % self.p
                    if v:
                        row[j] = v
                    else:
                        row.pop(j, None)
        return row

    def solution_nonzero_on(self, row, size):
        row = self.reduce(row)
        if not row:
            return None
        values = [0] * size
        values[min(row)] = 1
        for i, relation in sorted(self.pivots.items(), reverse=True):
            values[i] = -sum(a * values[j] for j, a in relation.items() if i != j) % self.p
        return values

    def add(self, row):
        row = self.reduce(row)
        if row:
            i = min(row)
            inv = pow(row[i], -1, self.p)
            self.pivots[i] = {j: a * inv % self.p for j, a in row.items()}


def analyze(table, action, p, m, forbidden, witness):
    n, d = len(table), len(action[0])
    assert m >= p > 1 and m % p == 0
    # Exponents in the criterion must be powers of the given prime.
    power = m
    while power % p == 0:
        power //= p
    assert power == 1
    forbidden = tuple(dict.fromkeys(forbidden))
    assert witness not in forbidden
    space = RowSpace(p)

    def put(row, a, b, j, coeff):
        if a and b and coeff:
            i = ((a - 1) * (n - 1) + (b - 1)) * d + j
            row[i] = row.get(i, 0) + coeff

    for a in range(1, n):
        for b in range(1, n):
            for c in range(1, n):
                for j in range(d):
                    row = {}
                    put(row, a, b, j, 1)
                    put(row, table[a][b], c, j, 1)
                    put(row, a, table[b][c], j, -1)
                    for k in range(d):
                        put(row, b, c, k, -action[a][j][k])
                    space.add(row)
    cocycle_rank = len(space.pivots)

    def cyclic(y):
        powers = [0]
        for _ in range(m):
            powers.append(table[powers[-1]][y])
        assert powers[m] == 0 and powers[m // p] != 0, (
            "cyclic tests require elements of exact order m"
        )
        norm_nonzero = any(
            sum(action[g][j][k] for g in powers[:-1]) % p
            for j in range(d) for k in range(d)
        )
        rows = [{} for _ in range(d)]
        for j, row in enumerate(rows):
            for g in powers[:-1]:
                put(row, g, y, j, 1)
        return norm_nonzero, rows

    for y in forbidden:
        norm_nonzero, rows = cyclic(y)
        if norm_nonzero:
            return {"possible": False, "nonzero_forbidden_norm": y}
        for row in rows:
            space.add(row)
    norm_nonzero, rows = cyclic(witness)
    size = (n - 1) ** 2 * d
    values = [0] * size if norm_nonzero else next(
        (v for row in rows if (v := space.solution_nonzero_on(row, size)) is not None), None
    )
    result = {
        "possible": values is not None,
        "variables": size,
        "cocycle_rank": cocycle_rank,
        "restricted_rank": len(space.pivots),
        "witness_norm_nonzero": norm_nonzero,
    }
    if values is None:
        return result

    def cocycle(a, b):
        if not a or not b:
            return (0,) * d
        i = ((a - 1) * (n - 1) + (b - 1)) * d
        return tuple(values[i:i + d])

    def mul(pair, other):
        u, a = pair
        v, b = other
        t = cocycle(a, b)
        return tuple((u[j] + sum(action[a][j][k] * v[k] for k in range(d)) + t[j]) % p
                     for j in range(d)), table[a][b]

    def top(y, v):
        x = (v, y)
        out = ((0,) * d, 0)
        for _ in range(m):
            out = mul(out, x)
        assert out[1] == 0
        return out[0]

    # Check the recovered witness in the actual multiplication law, not by
    # evaluating the echelon rows again. Also check normalized cocycle identities.
    for a in range(n):
        for b in range(n):
            for c in range(n):
                ca, cb = cocycle(a, b), cocycle(table[a][b], c)
                cc, cd = cocycle(a, table[b][c]), cocycle(b, c)
                assert all((ca[j] + cb[j] - cc[j]
                            - sum(action[a][j][k] * cd[k] for k in range(d))) % p == 0
                           for j in range(d))
    basis = [tuple(int(i == k) for i in range(d)) for k in range(d)]
    zero_and_basis = [(0,) * d, *basis]
    assert all(not any(top(y, v)) for y in forbidden for v in zero_and_basis)
    v = next(v for v in zero_and_basis if any(top(witness, v)))
    result["certificate_nonzero_entries"] = sum(bool(a) for a in values)
    result["witness_top_power_vector"] = top(witness, v)
    return result


def examples():
    for rank, expected in ((2, True), (3, False)):
        n = 1 << rank
        table = [[i ^ j for j in range(n)] for i in range(n)]
        action = [[[1]]] * n
        result = analyze(table, action, 2, 2, range(1, n - 1), n - 1)
        assert result["possible"] == expected
        print(f"C2^{rank}, central C2, only all-ones vector allowed: {json.dumps(result)}")
    # At order four, two lifts whose base elements differ by the C2 factor
    # cannot be separated by fourth powers in a central C2 extension.
    table8 = [[((i % 4 + j % 4) % 4) + 4 * ((i // 4) ^ (j // 4))
               for j in range(8)] for i in range(8)]
    result = analyze(table8, [[[1]]] * 8, 2, 4, [1], 5)
    assert not result["possible"]
    print(f"C4 x C2, distinguish 1 and 5 by central lift order: {json.dumps(result)}")
    # Odd-characteristic central power maps are additive already at m=p.
    table9 = [[((i % 3 + j % 3) % 3) + 3 * ((i // 3 + j // 3) % 3)
               for j in range(9)] for i in range(9)]
    result = analyze(table9, [[[1]]] * 9, 3, 3, [1, 3], 4)
    assert not result["possible"]
    print(f"C3^2, witness sum of two forbidden vectors: {json.dumps(result)}")
    # An involution with a nontrivial Jordan block on the coefficient module.
    table = [[0, 1], [1, 0]]
    action = [[[1, 0], [0, 1]], [[1, 1], [0, 1]]]
    result = analyze(table, action, 2, 2, [], 1)
    assert result["possible"] and result["witness_norm_nonzero"]
    print(f"C2, transvection action on C2^2: {json.dumps(result)}")
    # Forbidding all other elements in C2^2 is impossible if one acts as this
    # transvection: the lift norm itself forces an order-four element.
    table4 = [[i ^ j for j in range(4)] for i in range(4)]
    bad = analyze(table4, [action[i & 1] for i in range(4)], 2, 2, [1], 2)
    assert bad == {"possible": False, "nonzero_forbidden_norm": 1}
    print(f"C2^2, transvection on forbidden vector: {json.dumps(bad)}")


if __name__ == "__main__":
    examples()
