"""Generate byte lookup tables for the marked and forbidden crown moves."""
from gen_g0_certificate_words import digits, dot, pack


def gather(values):
    return hex(sum(value << (8*i) for i, value in enumerate(values)))


def main():
    moves = [(65,65),(0,84),(0,148),(0,21),(0,22)]
    moves += [(x,65) for x in (1,16,17,18,19)]
    moves += [(x,20) for x in (0,1,2,3,16,17,18,19,32,33,34,35,48,49,50,51)]
    print("module\n\npublic import Lucchini.Research.CrownF4PackedWalk\n\n@[expose] public section\n")
    print("namespace Lucchini.G0Moves\nopen CrownF4 LabelledCayleyReplay\n")
    print("def key : Fin 26 → Nat × Nat := ![" + ",".join(f"({x},{h})" for x,h in moves) + "]")
    print("def translation (i : Fin 26) : Nat := match i.val with")
    for i,(x,h) in enumerate(moves):
        a,b,c,d = digits(h)
        values = []
        for v in range(256):
            p,q,r,s = digits(v)
            values.append(x ^ pack((dot(a,b,p,q),dot(c,d,p,q),dot(a,b,r,s),dot(c,d,r,s))))
        print(f"  | {i} => {gather(values)}")
    print("  | _ => 0")
    print("def matrix (i : Fin 26) : Nat := match i.val with")
    for i,(_,h) in enumerate(moves):
        a,b,c,d = digits(h)
        values = []
        for v in range(256):
            p,q,r,s = digits(v)
            values.append(pack((dot(a,b,p,r),dot(a,b,q,s),dot(c,d,p,r),dot(c,d,q,s))))
        print(f"  | {i} => {gather(values)}")
    print("  | _ => 0")


if __name__ == "__main__":
    main()
