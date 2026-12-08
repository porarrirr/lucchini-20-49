"""Emit kernel-checked arithmetic shards for the 48 short relations."""
from argparse import ArgumentParser
from functools import reduce
from operator import xor
from pathlib import Path
import hashlib

from verify_crown_g0_export import Crown, load, vinv

DIGEST = "bf0d42023eb791ec06a9905912354aeaeeca29de73c1956250546013bf48ce7e"
LETTER_INDEX = {1: 1, 2: 2, 3: 0}  # CrownF4's order: x, a, b


def word_literal(w):
    return "[" + ",".join(f"({LETTER_INDEX[abs(a)]},{str(a < 0).lower()})" for a in w) + "]"


def row(v):
    return sum(x << (35*i) for i, x in enumerate(v))


def stripe(v):
    mask = (1 << 35) - 1
    data = [row(mask if x >> j & 1 else 0 for x in v) for j in range(3)]
    return "⟨" + ",".join(hex(x) for x in data + [row(x >> 3 for x in v)]) + "⟩"


def shift_cols(phi, start):
    return [row(x >> 3 for x in col[start:start+256]) for col in phi]


def markings(q, gen, sig, coc):
    def inv(x):
        low = x & 7
        return x ^ (coc[low][low] << 3)

    marks = dict(zip((1, 2, 3), zip(gen, sig)))
    for a in (1, 2, 3):
        g, f = marks[a]
        ginv = q.inv(g)
        marks[-a] = ginv, [inv(f[v]) for v in q.shift(ginv)]
    return marks


def short_relators(q, marks):
    def quot(w):
        return reduce(q.mul, (marks[a][0] for a in w), 0)

    levels = ((), (1,), (2,), (-2,), (1, 2), (1, -2), (2, 2), (1, 2, 2))
    tr = [w + (3,) + vinv(w) for w in levels]
    choices = {0: ()}
    for v in tr:
        choices.update({u ^ quot(v): w + v for u, w in choices.copy().items()})
    assert len(choices) == 256
    rels = [(1,)*3, (2,)*5, (1, -2, 1, -2), (3, 3)]
    rels += [vinv(a) + vinv(b) + a + b for i, a in enumerate(tr) for b in tr[i+1:]]
    for a in (1, 2):
        for w in tr:
            t = (a,) + w + (-a,)
            rels.append(t + vinv(choices[quot(t)]))
    assert len(rels) == 48 and all(quot(w) == 0 for w in rels)
    return rels


def root(q, marks, coc, w):
    v, r = 0, 0
    for a in reversed(w):
        g, f = marks[a]
        x = f[v]
        r = x ^ r ^ (coc[x & 7][r & 7] << 3)
        v = q.mul(g, v)
    assert v == 0
    return r


def affine_stages(q, g):
    """Recover a candidate bit-route; Lean checks the route independently."""
    t = q.mul(g, 0) % 256
    cols = [q.mul(g, 1 << i) % 256 ^ t for i in range(8)]
    matrix = [sum((cols[j] >> i & 1) << j for j in range(8)) for i in range(8)]
    ops = []
    for c in range(8):
        p = next(r for r in range(c, 8) if matrix[r] >> c & 1)
        if p != c:
            matrix[c], matrix[p] = matrix[p], matrix[c]
            ops.append(("swap", c, p))
        for r in range(8):
            if r != c and matrix[r] >> c & 1:
                matrix[r] ^= matrix[c]
                ops.append(("cx", r, c))
    assert matrix == [1 << i for i in range(8)]
    ops = list(reversed(ops)) + [("flip", i, 0) for i in range(8) if t >> i & 1]
    for i in range(256):
        j = i
        for op in ops:
            j = stage_map(op, j)
        assert j == q.mul(g, i) % 256
    return ops


def stage_map(op, i):
    kind, r, c = op
    if kind == "cx":
        return i ^ ((i >> c & 1) << r)
    if kind == "swap":
        return i ^ (((1 << r) | (1 << c)) if (i >> r ^ i >> c) & 1 else 0)
    return i ^ (1 << r)


def emit_routes(q, suffixes):
    programs = {g: affine_stages(q, g) for g in sorted(suffixes)}
    stages = {op: j for j, op in enumerate(sorted({op for p in programs.values() for op in p}))}
    for op, j in stages.items():
        dis = [stage_map(op, i)-i for i in range(256)]
        d = max(dis)
        assert d > 0 and all(x in (-d, 0, d) for x in dis)
        up, down = [sum(1 << i for i, a in enumerate(dis) if a == k) for k in (d, -d)]
        masks = [row((1 << 35)-1 if a == k else 0 for a in dis) for k in (d, -d, 0)]
        print(f"def sStage{j} : CachedStage := ⟨⟨{d},{hex(up)},{hex(down)}⟩,"
              + ",".join(map(hex,masks)) + "⟩")
        print(f"theorem validStage{j} : sStage{j}.Valid := by "
              f"refine ⟨?_,?_,?_⟩ <;> decide +kernel")
    print("def routes (k : Key) : List CachedStage :=")
    print("  match k with")
    for g, prog in programs.items():
        j, t = divmod(g, 256)
        print(f"  | ({t},{q.h[j]}) => [" + ",".join(f"sStage{stages[op]}" for op in prog) + "]")
    print("  | _ => []")


def emit(raw, block, offset, count, shared, fast):
    assert hashlib.sha256(Path(raw).read_bytes()).hexdigest() == DIGEST
    h, gen, coc, sig, phi = load(raw)
    q = Crown(h, gen)
    marks = markings(q, gen, sig, coc)
    selected = list(enumerate(short_relators(q, marks)[offset:offset+count], offset))
    print("import Lucchini.Research." + ("G0CachedWarp" if fast else "G0StripedImage"))
    print("open Lucchini Lucchini.G0StripedArithmetic Lucchini.G0StripedImage")
    print("open Lucchini.G0StripedWord Lucchini.LabelledCayleyReplay")
    if fast:
        print("open Lucchini.G0FastWarp Lucchini.G0CachedWarp")
    print("set_option maxRecDepth 16000")
    print("set_option maxHeartbeats 15000000")
    print("def recorded : Array Nat := #[" + ",".join(str(x) for row in coc for x in row) + "]")
    print("theorem actualRankOne : ∀ a b : Fin 8, recorded[8*a.val+b.val]?.getD 0 = "
          "rankCocycle a.val b.val := by decide +kernel")
    start = 256*block
    vertices = list(range(start, start+256))
    cols = shift_cols(phi, start)
    needed = set()
    traces = {}
    suffixes = set()
    for idx, w in selected:
        labels = []
        vs = vertices
        suf = 0
        for a in reversed(w):
            g, f = marks[a]
            suffixes.add(suf)
            suf = q.mul(g, suf)
            u = vs[0] // 256
            assert all(x // 256 == u for x in vs)
            needed.add((a, u))
            labels.append(stripe([f[x] for x in vs]))
            vs = [q.mul(g, x) for x in vs]
        assert vs == vertices
        traces[idx] = labels
    def direct_phi(k, v):
        return reduce(xor, (phi[j][v] for j in range(38) if k >> j & 1), 0)
    if shared:
        print("def key : Letter (Fin 3) → Nat × Nat := CrownF4.codeMark")
        for a, u in sorted(needed):
            f = marks[a][1]
            print(f"def s_{LETTER_INDEX[abs(a)]}_{int(a<0)}_{h[u]} : Stripe := "
                  + stripe(f[256*u:256*(u+1)]))
        print("def table (i : Letter (Fin 3)) (u : Nat) : Stripe :=")
        print("  match i.1.val, i.2, u with")
        for a, u in sorted(needed):
            m, n = LETTER_INDEX[abs(a)], int(a<0)
            print(f"  | {m}, {str(a<0).lower()}, {h[u]} => s_{m}_{n}_{h[u]}")
        print("  | _, _, _ => zeroStripe")
        for name, data in (("shifts", cols[:3]), ("centers", cols[3:])):
            print(f"def {name} : Fin {len(data)} → Nat := ![" + ",".join(map(hex,data)) + "]")
    if fast:
        emit_routes(q, suffixes)
    for idx, w in selected:
        k = root(q, marks, coc, w)
        if shared:
            print(f"def w{idx} : List (Letter (Fin 3)) := {word_literal(w)}")
            if fast:
                print(f"theorem routing{idx} : (routesOK key (fun k => (routes k).map CachedStage.stage) "
                      f"(CrownF4.crownKey 1) w{idx}).2 = true := by decide +kernel")
            term = "evalCached key table routes" if fast else "evalBlock key table"
            print(f"theorem bound{idx} : {term} {h[block]} w{idx} = "
                  f"(CrownF4.crownKey 1, imageStripe shifts centers {k&7} {k>>3}) "
                  ":= by decide +kernel")
        else:
            expr = "zeroStripe"
            for j, value in enumerate(traces[idx]):
                name = f"r{idx}_{j}"
                print(f"def {name} : Stripe := {value}")
                expr = f"(stripeMul {name} {expr} 256)"
            print(f"def e{idx} : Stripe := " + stripe([direct_phi(k, v) for v in vertices]))
            print(f"theorem numeric{idx} : {expr} = e{idx} := by decide +kernel")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("raw")
    p.add_argument("--block", type=int, required=True)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--count", type=int, default=48)
    p.add_argument("--shared", action="store_true")
    p.add_argument("--fast", action="store_true", help="use checked cached shift-mask routes")
    a = p.parse_args()
    if not (0 <= a.block < 60 and 0 <= a.start < a.start+a.count <= 48):
        p.error("block must be in [0,60) and the relation interval in [0,48)")
    emit(a.raw, a.block, a.start, a.count, a.shared or a.fast, a.fast)


if __name__ == "__main__":
    main()
