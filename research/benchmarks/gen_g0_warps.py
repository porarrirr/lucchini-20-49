"""Synthesize and emit checked lane permutations for the affine crown moves."""
from gen_g0_certificate_words import digits, dot, pack


def gather(values):
    return hex(sum(((1 << 35) - 1) << (35*i) for i in values))


def apply(op, x):
    target, control = op
    return x ^ (((x >> control) & 1 if control >= 0 else 1) << target)


def stages(x, h):
    a,b,c,d = digits(h)

    def perm(v):
        p,q,r,s = digits(v)
        return x ^ pack((dot(a,b,p,q),dot(c,d,p,q),dot(a,b,r,s),dot(c,d,r,s)))

    rows = [sum(((perm(1 << j) ^ x) >> i & 1) << j for j in range(8)) for i in range(8)]
    ops = [(i,-1) for i in range(8) if (x >> i) & 1]
    for i in range(8):
        j = next(j for j in range(i,8) if (rows[j] >> i) & 1)
        if i != j:
            rows[i],rows[j] = rows[j],rows[i]
            ops.extend(((i,j),(j,i),(i,j)))
        for j in range(8):
            if j != i and (rows[j] >> i) & 1:
                rows[j] ^= rows[i]
                ops.append((j,i))
    assert rows == [1 << i for i in range(8)]
    ops.reverse()
    for i in range(256):
        v = i
        for op in ops:
            v = apply(op,v)
        assert v == perm(i)
    return ops


def name(op):
    return f"step_{op[0]}_{op[1]+1}"


def main():
    moves = [(65,65),(0,84),(0,148),(0,21),(0,22)]
    moves += [(x,65) for x in (1,16,17,18,19)]
    moves += [(x,20) for x in (0,1,2,3,16,17,18,19,32,33,34,35,48,49,50,51)]
    programs = [stages(x,h) for x,h in moves]
    print("""module

public import Lucchini.Research.G0Moves
public import Lucchini.Research.G0RowWarp

@[expose] public section

namespace Lucchini.G0CrownWarp
open G0CertificateLanes G0RowWarp""")
    for op in sorted({op for program in programs for op in program}):
        groups = [[],[],[]]
        for x in range(256):
            y = apply(op,x)
            groups[0 if y > x else 1 if y < x else 2].append(x)
        a,b,c = map(gather,groups)
        print(f"def {name(op)} : Stage := ⟨{1 << op[0]}, {a}, {b}, {c}⟩")
    print("def program (i : Fin 26) : List Stage := match i.val with")
    for i,program in enumerate(programs):
        print(f"  | {i} => [" + ",".join(map(name,program)) + "]")
    print("  | _ => []")
    print("end Lucchini.G0CrownWarp")


if __name__ == "__main__":
    main()
