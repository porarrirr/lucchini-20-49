#!/usr/bin/env python3
"""Verify the 2-generator crown obstruction for Q = M_2(F_4) ⋊ SL_2(4).

Every generating pair (h1, h2) of SL_2(4) (38 conjugacy orbits) satisfies
|Z^1(SL_2(4), V)| = 64 = 4^3 on V = F_4^2, so dim_{F_4}(V^2 / Z^1) = 1 < 2.
Hence every 2-generated subgroup of Q = V^2 ⋊ SL_2(4) surjecting onto SL_2(4)
intersects M_2(F_4) = V^2 in a proper SL_2(4)-submodule of matrices of rank <= 1
(determinant 0), containing no invertible ("good") involution.
"""

def fm(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return r

def mm(x, y):
    return (
        fm(x[0], y[0]) ^ fm(x[1], y[2]),
        fm(x[0], y[1]) ^ fm(x[1], y[3]),
        fm(x[2], y[0]) ^ fm(x[3], y[2]),
        fm(x[2], y[1]) ^ fm(x[3], y[3]),
    )

def main() -> None:
    H = [(1, 0, 0, 1)]
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if (a, b, c, d) != (1, 0, 0, 1) and (fm(a, d) ^ fm(b, c)) == 1:
                        H.append((a, b, c, d))
    assert len(H) == 60
    hi = {m: i for i, m in enumerate(H)}
    hm = [[hi[mm(H[i], H[j])] for j in range(60)] for i in range(60)]
    inv_h = [hm[i].index(0) for i in range(60)]

    actV = [[0] * 16 for _ in range(60)]
    for h, (a, b, c, d) in enumerate(H):
        for v in range(16):
            x, y = v & 3, (v >> 2) & 3
            actV[h][v] = (fm(a, x) ^ fm(b, y)) | ((fm(c, x) ^ fm(d, y)) << 2)

    seen_pairs = set()
    reps = []
    for h1 in range(60):
        for h2 in range(60):
            S = {0}
            q = [0]
            for x in q:
                for g in (h1, h2):
                    y = hm[x][g]
                    if y not in S:
                        S.add(y)
                        q.append(y)
            if len(S) == 60:
                canon = min(
                    (hm[hm[g][h1]][inv_h[g]], hm[hm[g][h2]][inv_h[g]])
                    for g in range(60)
                )
                if canon not in seen_pairs:
                    seen_pairs.add(canon)
                    reps.append(canon)

    assert len(reps) == 38
    for h1, h2 in reps:
        z1_count = 0
        for v1 in range(16):
            for v2 in range(16):
                S = {(0, 0)}
                q = [(0, 0)]
                for h, v in q:
                    for gh, gv in ((h1, v1), (h2, v2)):
                        nh = hm[h][gh]
                        nv = v ^ actV[h][gv]
                        if (nh, nv) not in S:
                            S.add((nh, nv))
                            q.append((nh, nv))
                if len(S) == 60:
                    z1_count += 1
        assert z1_count == 64, f"Unexpected |Z^1|={z1_count} for {(h1, h2)}"

    print("PASS: all 38 SL_2(4) generating-pair orbits have |Z^1(SL_2(4), F_4^2)| = 64 (dim_{F_4}(V^2/Z^1) = 1).")

if __name__ == "__main__":
    main()
