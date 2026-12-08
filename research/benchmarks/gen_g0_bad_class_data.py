"""Produce the finite witness rows for Lean's BAD conjugacy check."""

from collections import deque
from itertools import product


FIELD_PRODUCT = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


def mm(h, k):
    a, b, c, d = h
    e, f, g, i = k
    m = FIELD_PRODUCT
    return (
        m[a][e] ^ m[b][g],
        m[a][f] ^ m[b][i],
        m[c][e] ^ m[d][g],
        m[c][f] ^ m[d][i],
    )


def bits(v):
    return tuple((v >> (2 * i)) & 3 for i in range(4))


def packed(t):
    return sum(x << (2 * i) for i, x in enumerate(t))


def determinant(t):
    a, b, c, d = t
    return FIELD_PRODUCT[a][d] ^ FIELD_PRODUCT[b][c]


def matrix_action(h, v):
    a, b, c, d = h
    e, f, g, i = bits(v)
    m = FIELD_PRODUCT
    return packed((
        m[a][e] ^ m[b][f],
        m[c][e] ^ m[d][f],
        m[a][g] ^ m[b][i],
        m[c][g] ^ m[d][i],
    ))


def enumerate_witnesses():
    identity = (1, 0, 0, 1)
    matrices = [identity] + [
        t for t in product(range(4), repeat=4)
        if t != identity and determinant(t) == 1
    ]
    ids = {h: i for i, h in enumerate(matrices)}
    mprod = [[ids[mm(p, q)] for q in matrices] for p in matrices]
    minv = [row.index(0) for row in mprod]
    act = [[matrix_action(h, v) for v in range(256)] for h in matrices]

    def mul(x, y):
        return (mprod[x >> 8][y >> 8] << 8) | ((x & 255) ^ act[x >> 8][y & 255])

    def inv(x):
        h = minv[x >> 8]
        return (h << 8) | act[h][x & 255]

    def key(x):
        return (x & 255, packed(matrices[x >> 8]))

    def order(x):
        y = x
        for i in range(1, 61):
            if y == 0:
                return i
            y = mul(y, x)
        raise ValueError("order greater than 60")

    marks = (512, 768, 65)
    orders = [order(x) for x in range(15360)]
    reps = []
    witnesses = {}
    for o in (2, 4):
        for q in range(1, 15360):
            if orders[q] != o or (q < 256 and determinant(bits(q))) or q in witnesses:
                continue
            i = len(reps)
            reps.append(q)
            witnesses[q] = (i, 0)
            pending = deque([q])
            while pending:
                x = pending.popleft()
                _, c = witnesses[x]
                for a in marks:
                    y = mul(mul(a, x), inv(a))
                    if y not in witnesses:
                        witnesses[y] = (i, mul(a, c))
                        pending.append(y)
    assert len(reps) == 21
    assert len(witnesses) == 3915
    rows = [packed(h) for h in matrices]
    ws = [0] * 15360
    for x, (i, c) in witnesses.items():
        assert mul(mul(c, reps[i]), inv(c)) == x
        t, h = key(c)
        ws[x] = t | h << 8 | i << 16
    return [key(x) for x in reps], rows, ws


def render():
    reps, rows, ws = enumerate_witnesses()
    print("module\n\npublic import Lucchini.Research.G0BadKeys")
    print()
    print("@[expose] public section\n\nnamespace Lucchini.G0BadClassData")
    print()
    print("open G0BadKeys")
    print()
    print("set_option maxRecDepth 12000")
    print("set_option maxHeartbeats 0")
    print()
    print("def keyArray : Array Key := #[" + ",".join(f"({t},{h})" for t,h in reps) + "]")
    print("def repKey (i : Nat) : Key := keyArray[i]?.getD (0,65)")
    print()
    print("def matrixRows : Fin 60 → Nat := ![" + ",".join(map(str, rows)) + "]")
    for i, h in enumerate(rows):
        values = ws[256*i:256*(i+1)]
        print()
        print(f"def row{i} : Array Nat := #[")
        for k in range(0, 256, 16):
            print("  " + ", ".join(map(str,values[k:k+16])) + ("," if k<240 else ""))
        print("]")
        print(f"theorem checked{i} : checkRow repKey {h} row{i} = true := by decide +kernel")
    print()
    print("def rows : Fin 60 → Array Nat := ![" + ",".join(f"row{i}" for i in range(60)) + "]")
    print()
    print("theorem checkedRows (i : Fin 60) : checkRow repKey (matrixRows i) (rows i) = true := by")
    print("  fin_cases i")
    for i in range(60):
        print(f"  · exact checked{i}")
    print()
    print("end Lucchini.G0BadClassData")


if __name__ == "__main__":
    render()
