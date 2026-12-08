"""Emit the rank-one direction certificate for every packed G0 vertex."""
import argparse
from pathlib import Path
from struct import iter_unpack


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export")
    p.add_argument("--blocks", type=int, default=60)
    a = p.parse_args()
    blob = Path(a.export).read_bytes()
    if blob[:8] != b"CROWN38\0":
        p.error("wrong format")
    n, d, z, *data = (x for x, in iter_unpack("<Q", blob[8:]))
    if (n,d,z) != (15360,3,35) or len(data) != 127 + n*41:
        p.error("wrong dimensions")
    if not 1 <= a.blocks <= 60:
        p.error("invalid block count")
    basis = 127+3*n
    print("import Lucchini.Research.G0FixedDirection")
    print("namespace Lucchini.ActualG0FixedDirection")
    print("open CrownG0Packing G0FixedDirection")
    print("set_option maxRecDepth 10000")
    print("def raw : Array Nat := #[" + ",".join(map(str,data[63:127])) + "]")
    print("def B (a b : Nat) : Nat := raw[8*a+b]?.getD 0")
    print("theorem table_ok : checkTable B = true := by decide +kernel")
    print("theorem direction_ok : checkDirection B markedDirection = true := by decide +kernel")
    for k in range(a.blocks):
        names = []
        for j in (22,25,28,29):
            start = basis+(j+3)*n+256*k
            values=data[start:start+256]
            if any(v % 8 or v >= 1<<38 for v in values):
                p.error("invalid central value")
            word=sum((v >> 3) << (35*i) for i,v in enumerate(values))
            name=f"block{k}_{j}"
            names.append(name)
            print(f"def {name} : Nat := 0x{word:x}")
        a1,b,c,d1=names
        print(f"theorem block{k}_ok : {a1} ^^^ {b} ^^^ {c} ^^^ {d1} = repeat35 markedDirection 256 := by decide +kernel")
        print(f"theorem block{k}_fixed (i : Fin 256) : " +
              " ^^^ ".join(f"field35 {v} i.val" for v in names) + " = markedDirection := by")
        print(f"  exact block_coverage {a1} {b} {c} {d1} markedDirection 256 (by decide) block{k}_ok _ i.isLt")
    print("end Lucchini.ActualG0FixedDirection")


if __name__ == "__main__":
    main()
