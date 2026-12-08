"""Generate the G0 relator coefficients and the marked BAD lifting words."""
import argparse
from collections import deque
from itertools import product
from pathlib import Path
import struct

Q_ORDER = 15360
MARKS = [512, 768, 65]
ROOT = 65


def fm(a, b):
    return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[a][b]


def digits(n):
    return tuple((n >> (2*i)) & 3 for i in range(4))


def pack(xs):
    return sum(v << (2*i) for i, v in enumerate(xs))


def dot(a, b, c, d):
    return fm(a, c) ^ fm(b, d)


def inverse_word(w):
    return [-i for i in reversed(w)]


def conjugate(w, v):
    return w + v + inverse_word(w)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export")
    args = parser.parse_args()
    blob = Path(args.export).read_bytes()
    assert blob[:8] == b"CROWN38\0"
    words = [n for n, in struct.iter_unpack("<Q", blob[8:])]
    assert words[:3] == [Q_ORDER, 3, 35] and words[63:66] == MARKS
    matrix = words[3:63]
    assert matrix[0] == ROOT
    index = {a: i for i, a in enumerate(matrix)}
    assert len(index) == 60

    def action(h, t):
        a, b, c, d = digits(h)
        x, y, z, w = digits(t)
        return pack((dot(a,b,x,y), dot(c,d,x,y), dot(a,b,z,w), dot(c,d,z,w)))

    actions = [[action(h, t) for t in range(256)] for h in matrix]
    matprod = [
        [index[pack((dot(a,b,x,z), dot(a,b,y,w), dot(c,d,x,z), dot(c,d,y,w)))]
         for x,y,z,w in map(digits, matrix)]
        for a,b,c,d in map(digits, matrix)
    ]

    def mul(a,b):
        h, x = divmod(a,256)
        k, y = divmod(b,256)
        return matprod[h][k]*256 + (x ^ actions[h][y])

    def inv(a):
        h, x = divmod(a,256)
        k = matprod[h].index(0)
        return k*256 + actions[k][x]

    def qword(w):
        v = 0
        for x in w:
            mark = MARKS[abs(x)-1]
            v = mul(v, mark if x > 0 else inv(mark))
        return v

    eight = [conjugate(w,[3]) for w in ([],[1],[2],[-2],[1,2],[1,-2],[2,2],[1,2,2])]
    translate = {0:[]}
    for w in eight:
        k = qword(w)
        translate |= {t ^ k : u + w for t,u in translate.items()}
    assert len(translate) == 256
    relators = [[1,1,1], [2,2,2,2,2], [1,-2,1,-2], [3,3]]
    for i, j in product(range(8), repeat=2):
        if i < j:
            a,b = eight[i],eight[j]
            relators.append(inverse_word(a) + inverse_word(b) + a + b)
    for g in [1,2]:
        for v in eight:
            w = conjugate([g],v)
            relators.append(w + inverse_word(translate[qword(w)]))
    assert len(relators) == 48 and all(qword(w) == 0 for w in relators)

    B = words[66:130]
    lift = [words[130+i*Q_ORDER:130+(i+1)*Q_ORDER] for i in range(3)]

    def km(a,b):
        return a ^ b ^ (B[(a % 8)*8+b%8] << 3)

    def root(w):
        v = z = 0
        for x in reversed(w):
            i = abs(x)-1
            if x > 0:
                value = lift[i][v]
                v = mul(MARKS[i],v)
            else:
                v = mul(inv(MARKS[i]),v)
                value = lift[i][v]
                value ^= B[(value%8)*9] << 3
            z = km(value,z)
        assert v == 0
        return z

    path = {0:[]}
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for i, g in enumerate(MARKS,1):
            q = mul(v,g)
            if q not in path:
                path[q] = path[v] + [i]
                queue.append(q)
    assert len(path) == Q_ORDER
    bad = [1,16,17,18,19,256,257,258,259,272,273,274,275,288,289,290,291,304,305,306,307]

    def lean_word(xs):
        return "[" + ",".join(f"({abs(x)%3},{str(x<0).lower()})" for x in xs) + "]"

    print("module\n\npublic import Lucchini.Research.G0CertificateEval")
    print("\n@[expose] public section\n\nnamespace Lucchini.G0CertificateWords\n")
    print("open G0CertificateEval\n")
    print("def badWords : Array Word := #[")
    print(",\n".join("  " + lean_word(path[v]) for v in bad))
    print("]\n")
    print("def relatorWords : Array Word := #[")
    print(",\n".join("  " + lean_word(w) for w in relators))
    print("]\n")
    print("def relatorCoeff : Array Nat := #[")
    print("  " + ",".join(str(root(w)) for w in relators))
    print("]\n")
    print("end Lucchini.G0CertificateWords")


if __name__ == "__main__":
    main()
