"""Emit rank-20 packed cocycle data and independently checked witness goals.

Use PYTHONPATH=Lucchini/Research in the portable #137 replay checkout.
The generated Lean data are untrusted. The Lean witness theorem is checked
against the generated table, not against a claimed order in this script.
"""
import argparse
import gzip
import json

from check_crown_central_dual import Dual
from check_crown_dual_core import data
from crown_word_lift import Crown, det


def show_label(label):
    v, z = label
    return f"({v},{str(bool(z)).lower()})"


def emit(dual, frame=None):
    group, f = Crown(), Dual(dual)
    if f.d != 173:
        raise ValueError("not the rank-20 retained parity space")
    chord, _, _ = data(group, f)
    complement_bytes = [j for j in range(256) if det(j) == 1]
    tables = {j: [(0, 0)] * 768 for j in complement_bytes}
    for i, q in enumerate(group.q):
        h, v = divmod(q, 256)
        for j in range(3):
            index = chord.get(3 * i + j)
            if index is not None:
                tables[complement_bytes[h]][3*v + j] = f.image[index-1][:2]

    print("import Lucchini.Research.CrownCore20Interface")
    print("namespace Lucchini.CrownCore20Data")
    print("open BinaryCrownLabels")
    print("set_option maxRecDepth 6400")
    print("def diagonal : Nat :=", f.square)
    print("def lower : Array Nat := #[" + ",".join(map(str, f.cross)) + "]")
    print("def row (i : Fin 173) : Nat := lower[i.val]!")
    for h, tab in tables.items():
        print(f"def labels{h} : Array PackedLabel := #[")
        for i in range(0, len(tab), 12):
            print("  " + ",".join(map(show_label, tab[i:i+12])) +
                  ("," if i+12 < len(tab) else ""))
        print("]")
    print("def table (i : Fin 3) (q : Nat × Nat) : PackedLabel :=")
    print("  let v := q.1 * 3 + i.val")
    print("  match q.2 with")
    for h in complement_bytes:
        print(f"  | {h} => labels{h}[v]?.getD (0,false)")
    print("  | _ => (0,false)")
    print("theorem root_label : table 0 (0,65) = (0,false) := by decide +kernel")
    print("theorem mark_label : table 0 (65,65) = (1,false) := by decide +kernel")
    print("theorem diagonal_agrees : diagonal = core20Diag := by decide +kernel")
    print("""theorem actual_mark_order_eight :
    orderOf (labelledMark CrownF4.marks (crownLabels core20Diag row table) 0) = 8 := by
  apply core20_mark_order_eight
  · unfold crownLabels
    rw [CrownF4.identity_key, root_label]
    ext i <;> simp [fromMasks]
  · unfold crownLabels
    rw [CrownF4.markX_key, mark_label]

theorem reduces_to_forbidden_checks
    (hbad : ∀ y : CrownCore20Interface.Core row table,
      (labelledProjection CrownF4.marks (crownLabels core20Diag row table) y)^4 = 1 →
      ¬ CrownF4.good (labelledProjection CrownF4.marks (crownLabels core20Diag row table) y) →
      ∀ v : CrownF4.Q, (y.val^4).left v = 1) :
    ¬ Kourovka.«20.49».kourovka_20_49 :=
  CrownCore20Interface.notKourovka_of_core20_coordinates row table root_label mark_label hbad""")
    if frame is not None:
        opener = gzip.open if str(frame).endswith(".gz") else open
        # Check the second recorded base word: it includes inverse letters.
        with opener(frame, "rt") as stream:
            next(stream)
            word = json.loads(next(stream))
        if any(a not in (-3,-2,-1,1,2,3) for a in word):
            raise ValueError("invalid signed letter in frame")
        words = ",".join(f"({abs(a)-1},{str(a<0).lower()})" for a in word)
        print("def sampleWord : List (LabelledCayleyReplay.Letter (Fin 3)) := [" + words + "]")
        print("theorem lower_bounded : ∀ i : Fin 173, row i < 2^i.val := by decide +kernel")
        print("""def sampleFourth : List (LabelledCayleyReplay.Letter (Fin 3)) :=
  sampleWord ++ sampleWord ++ sampleWord ++ sampleWord
set_option maxHeartbeats 12000000 in
theorem sample_root_bits :
    wordBits core20Diag row
      (LabelledCayleyReplay.labelsAlongKey CrownF4.stepKey table (0,65) sampleFourth)
      = (0,false) := by decide +kernel
theorem sample_root_coord :
    (LabelledCayleyReplay.eval CrownF4.marks (crownLabels core20Diag row table)
      sampleFourth).left 1 = 1 := by
  have h := crown_wordBits_spec core20Diag row lower_bounded table (1 : CrownF4.Q) sampleFourth
  rw [CrownF4.identity_key] at h
  change fromMasks core20Diag row
    (wordBits core20Diag row
      (LabelledCayleyReplay.labelsAlongKey CrownF4.stepKey table (0,65) sampleFourth)).1
    (wordBits core20Diag row
      (LabelledCayleyReplay.labelsAlongKey CrownF4.stepKey table (0,65) sampleFourth)).2 = _ at h
  rw [sample_root_bits] at h
  rw [← h]
  ext i <;> simp [fromMasks]

theorem sample_is_bad_key :
    CrownF4.badKey (LabelledCayleyReplay.endpointKey CrownF4.stepKey (0,65) sampleWord)
      = true := by decide +kernel

theorem sample_is_forbidden :
    let q := (LabelledCayleyReplay.eval CrownF4.marks
      (crownLabels core20Diag row table) sampleWord).right
    q^4 = 1 ∧ ¬ CrownF4.good q := by
  rw [LabelledCayleyReplay.eval_right]
  have hk := LabelledCayleyReplay.endpointKey_spec CrownF4.marks CrownF4.crownKey
    CrownF4.stepKey CrownF4.stepKey_spec (1 : CrownF4.Q) sampleWord
  rw [CrownF4.identity_key, one_mul] at hk
  apply (CrownF4.badKey_spec _).mp
  rw [← hk]
  exact sample_is_bad_key""")
    print("end Lucchini.CrownCore20Data")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dual")
    parser.add_argument("--frame", help="add a check of one actual signed frame word")
    args = parser.parse_args()
    emit(args.dual, args.frame)


if __name__ == "__main__":
    main()
