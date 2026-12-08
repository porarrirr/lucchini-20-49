"""Emit the kernel-facing packed tables from the portable compact G0 export."""
import argparse
import struct
from pathlib import Path


def pack(values, width):
    return "0x" + format(sum(value << (width * i) for i, value in enumerate(values)), "x")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    args = parser.parse_args()
    blob = args.export.read_bytes()
    if blob[:8] != b"CROWN38\0":
        parser.error("wrong export magic")
    n, d, z, *data = (x for x, in struct.iter_unpack("<Q", blob[8:]))
    if (n, d, z) != (15360, 3, 35) or len(data) != 127 + n * 41:
        parser.error("unexpected export dimensions")
    keys = data[:60]
    if len(set(keys)) != 60 or keys[0] != 65 or data[60:63] != [512, 768, 65]:
        parser.error("unexpected crown marking")
    print("module\n\npublic import Lucchini.Research.G0FixedDirection")
    print("public import Lucchini.Research.G0RowArithmetic\n\n@[expose] public section\n")
    print("namespace Lucchini.ActualG0Data")
    print("open CrownG0Packing G0FixedDirection")
    print("open G0RowArithmetic (Row label valid mask)")
    print("set_option maxRecDepth 10000")
    print("def cocycle : Array Nat := #[" + ",".join(map(str, data[63:127])) + "]")
    print("def B (a b : Nat) : Nat := cocycle[a*8+b]?.getD 0")
    print("theorem table_ok : checkTable B = true := by decide +kernel")
    print("theorem direction_ok : checkDirection B markedDirection = true := by decide +kernel")
    print("abbrev K := Kernel B table_ok")
    for k in range(60):
        print(f"def liftRow{k} : Array Row := #[")
        for i in range(3):
            start = 127 + i * n + 256 * k
            values = data[start:start + 256]
            if any(v >= 1 << 38 for v in values):
                parser.error("out-of-range lift")
            planes = [pack([((1 << 35) - 1) if v & (1 << j) else 0 for v in values], 35)
                      for j in range(3)]
            high = pack([v >> 3 for v in values], 35)
            print("  ⟨" + ", ".join([*planes, high]) + "⟩" + ("," if i < 2 else ""))
        print("]")
        print(f"def baseRow{k} : Array Nat := #[")
        for i in range(38):
            start = 127 + (i + 3) * n + 256 * k
            values = data[start:start + 256]
            low = (1 << i) if i < 3 else 0
            if any(v >= 1 << 38 or v % 8 != low for v in values):
                parser.error("out-of-range base value or unexpected low part")
            print("  " + pack([v >> 3 for v in values], 35) + ("," if i < 37 else ""))
        print("]")
    print("def rowIndex (h : Nat) : Fin 60 :=")
    print("  match h with")
    for k, key in enumerate(keys):
        print(f"  | {key} => {k}")
    print("  | _ => 0")
    for tag in ("lift", "base"):
        print(f"def {tag}Row (r : Fin 60) : Array {'Row' if tag == 'lift' else 'Nat'} :=")
        print("  match r.val with")
        for k in range(60):
            print(f"  | {k} => {tag}Row{k}")
        print(f"  | _ => {tag}Row0")
    print("def basePacked (r : Fin 60) (i : Fin 38) : Nat := (baseRow r)[i.val]?.getD 0")
    print("def liftPacked (i : Fin 3) (h : Nat) : Row := (liftRow (rowIndex h))[i.val]?.getD G0RowArithmetic.zero")
    print("def liftField (i : Fin 3) (p : Nat × Nat) : Nat := label (liftPacked i p.2) p.1")
    print("private def planeOK (x : Nat) (i : Nat) : Bool :=")
    print("  let v := G0CertificateLanes.field 35 x i")
    print("  v == 0 || v == mask true")
    print("private def liftRowOK (r : Fin 60) : Bool := (List.ofFn fun i : Fin 3 =>")
    print("  let w := (liftRow r)[i.val]?.getD G0RowArithmetic.zero")
    print("  (List.range 256).all fun j => planeOK w.a j && planeOK w.b j && planeOK w.c j).all id")
    print("set_option maxHeartbeats 0 in")
    print("private theorem liftRow_checked (r : Fin 60) : liftRowOK r = true := by")
    print("  fin_cases r <;> decide +kernel")
    print("private theorem plane_ok {x j : Nat} (h : planeOK x j = true) :")
    print("    ∃ b : Bool, G0CertificateLanes.field 35 x j = mask b := by")
    print("  simp only [planeOK, Bool.or_eq_true, beq_iff_eq] at h")
    print("  exact h.elim (fun h0 => ⟨false,h0⟩) (fun h1 => ⟨true,h1⟩)")
    print("theorem valid_liftPacked (i : Fin 3) (h j : Nat) (hj : j < 256) : valid (liftPacked i h) j := by")
    print("  have ha := List.all_eq_true.mp (liftRow_checked (rowIndex h)) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)")
    print("  change ((List.range 256).all fun n =>")
    print("    planeOK (liftPacked i h).a n && planeOK (liftPacked i h).b n && planeOK (liftPacked i h).c n) = true at ha")
    print("  have hb := List.all_eq_true.mp ha j (List.mem_range.mpr hj)")
    print("  rw [Bool.and_eq_true] at hb")
    print("  rcases hb with ⟨hab,hc⟩")
    print("  rw [Bool.and_eq_true] at hab")
    print("  rcases hab with ⟨ha,hb'⟩")
    print("  obtain ⟨a,he⟩ := plane_ok ha")
    print("  obtain ⟨b,hf⟩ := plane_ok hb'")
    print("  obtain ⟨c,hg⟩ := plane_ok hc")
    print("  exact ⟨a,b,c,he,hf,hg⟩")
    print("def baseField (i : Fin 38) (p : Nat × Nat) : Nat :=")
    print("  field35 (basePacked (rowIndex p.2) i) p.1")
    for k in range(60):
        args = " ^^^ ".join(f"basePacked {k} {j + 3}" for j in (22, 25, 28, 29))
        print(f"theorem direction_row{k} : {args} = repeat35 markedDirection 256 := by decide +kernel")
    print("theorem direction_block (r : Fin 60) :")
    print("    basePacked r 25 ^^^ basePacked r 28 ^^^ basePacked r 31 ^^^ basePacked r 32 =")
    print("    repeat35 markedDirection 256 := by")
    print("  fin_cases r")
    for k in range(60):
        print(f"  · exact direction_row{k}")
    print("end Lucchini.ActualG0Data")


if __name__ == "__main__":
    main()
