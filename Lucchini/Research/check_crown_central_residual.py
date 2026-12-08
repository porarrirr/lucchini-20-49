"""Compare the C++ central-residual solver with complete small group enumeration."""
import itertools
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from check_crown_central_dual import Dual


def mult(x, y):
    a, b, c = x
    d, e, f = y
    return (a+d) % 4, (b+e) % 4, (c ^ f ^ (b*d & 1))


def inv(x):
    a, b, c = x
    return (-a) % 4, (-b) % 4, c ^ (a*b & 1)


elements = list(itertools.product(range(4), range(4), range(2)))
identity = (0, 0, 0)


def group_word(w):
    x = identity
    for a in w:
        g = (1, 0, 0) if abs(a) == 1 else (0, 1, 0)
        x = mult(x, g if a > 0 else inv(g))
    return x


def normal_span(words):
    conj = {mult(mult(g, group_word(w)), inv(g)) for g in elements for w in words}
    out = {identity}
    queue = [identity]
    for x in queue:
        for g in conj:
            v = mult(x, g)
            if v not in out:
                out.add(v)
                queue.append(v)
    return out


def main(exe):
    n = 0
    rng = random.Random(2049)
    targets = [(1, 1), (2, 2), (1, 2, -1, -2), (1, 1, 2, 2),
               (1, 2, 1, 2), ()]
    # A single odd-parity relator, mixed constraint, duplicate, and empty set.
    cases = [[], [(1, 2)], [(1, 2), (1, 2)], [(1, 2, -1, -2)],
             [(2, 2), (1, 1)], [(1,), (2,)]]
    for _ in range(24):
        cases.append([tuple(rng.choice((1, 2, -1, -2)) for _ in range(rng.randrange(9)))
                      for _ in range(rng.randrange(6))])
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "rows"
        dual_path = Path(td) / "dual"
        for rel in cases:
            span = normal_span(rel)
            for tgt in targets:
                with path.open("wb") as f:
                    f.write(struct.pack("<I", 2))
                    for w in [tgt, *rel]:
                        f.write(struct.pack("<I" + "i"*len(w), len(w), *w))
                expected = 0 if group_word(tgt) in span else 2
                result = subprocess.run([exe, str(path), str(dual_path)], check=False,
                                        capture_output=True, text=True)
                assert result.returncode == expected, (rel, tgt, result, expected)
                if expected == 2:
                    dual = Dual(dual_path)
                    assert dual.evaluate(tgt) == (0, 1)
                    assert all(dual.evaluate(w) == (0, 0) for w in rel)
                n += 1
    print(f"{n} exact rank-two membership comparisons passed")


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve()))
