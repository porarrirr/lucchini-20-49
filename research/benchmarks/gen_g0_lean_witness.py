"""Generate and kernel-check the concrete K0 table and marked lift of #149."""
import argparse
from pathlib import Path
from struct import iter_unpack


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export")
    a = p.parse_args()
    blob = Path(a.export).read_bytes()
    if blob[:8] != b"CROWN38\0":
        raise ValueError("not a #149 compact export")
    n, d, z, *data = (x for x, in iter_unpack("<Q", blob[8:]))
    if (n,d,z) != (15360,3,35) or len(data) != 127 + n*41:
        raise ValueError("unexpected export dimensions")
    hm = data[:60]
    mark = data[60:63]
    if len(set(hm)) != 60 or hm[0] != 65 or mark != [512,768,65]:
        raise ValueError("unexpected sparse indexing")
    c = data[63:127]
    f = data[127+2*n:127+3*n]
    other = f[65]
    other_c = c[9*(other%8)]
    if f[0] != 0 or not (0 < other_c < 1<<35):
        raise ValueError("unexpected positive witness format")
    i = (other_c & -other_c).bit_length()-1
    print("import Lucchini.Research.CrownG0Packing")
    print("import Lucchini.Research.WreathLeftCoordinate")
    print("import Lucchini.Research.CrownF4PackedWalk")
    print("namespace Lucchini.CrownG0Replay")
    print("open CrownG0Packing WreathLeftCoordinate")
    print("set_option maxRecDepth 6400")
    print("def cocycle : Array Nat := #["+",".join(map(str,c))+"]")
    print("def B (a b : Nat) : Nat := cocycle[a*8+b]?.getD 0")
    print("theorem B_check : checkTable B = true := by decide +kernel")
    for j,h in enumerate(hm):
        print(f"def row{h} : Array Nat := #[")
        for k in range(0,256,16):
            print("  "+",".join(map(str,f[256*j+k:256*j+k+16]))+
                  ("," if k<240 else ""))
        print("]")
    print("def readX (x : Nat × Nat) : Nat :=")
    print("  match x.2 with")
    for h in hm:
        print(f"  | {h} => row{h}[x.1]?.getD 0")
    print("  | _ => 0")
    print("def tag : Nat :=",other)
    print("theorem root_label : readX (0,65) = 0 := by decide +kernel")
    print("theorem other_label : readX (65,65) = tag := by decide +kernel")
    print(f"theorem sq_bit : (B (tag%8) (tag%8)).testBit ({i} : Nat) = true := by decide +kernel")
    print("""def Xlabels (q : CrownF4.Q) : Kernel B B_check :=
  let v := readX (CrownF4.crownKey q)
  unpack B B_check (v%8) (v/8)

theorem actual_X_order : orderOf (ofLeft CrownF4.markX Xlabels) = 8 := by
  apply order_eight_of_two_left_labels
  · exact CrownF4.good_pow_two _ CrownF4.markX_good
  · unfold Xlabels
    rw [CrownF4.identity_key, root_label]
    exact unpack_zero B B_check
  · unfold Xlabels
    rw [CrownF4.markX_key, other_label]""")
    print(f"    exact unpack_sq_ne_one B B_check (tag%8) (tag/8) (by decide) {i} sq_bit")
    print("  · exact kernel_four B B_check")
    print("end Lucchini.CrownG0Replay")


if __name__ == "__main__":
    main()
