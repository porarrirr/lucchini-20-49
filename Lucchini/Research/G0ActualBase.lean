module

public import Lucchini.Research.G0ActualData
public import Lucchini.Research.CrownF4SmallIndex

@[expose] public section

namespace Lucchini.ActualG0Data

open CrownG0Packing G0FixedDirection PackedBinaryRows WreathLeftCoordinate

theorem first_key_lt (q : CrownF4.Q) : (CrownF4.crownKey q).1 < 256 := by
  rcases q with ⟨w,h⟩
  change CrownF4.pack4 (w.toAdd.1 0) (w.toAdd.1 1) (w.toAdd.2 0) (w.toAdd.2 1) < 256
  have ha := (CrownF4.encode (w.toAdd.1 0)).isLt
  have hb := (CrownF4.encode (w.toAdd.1 1)).isLt
  have hc := (CrownF4.encode (w.toAdd.2 0)).isLt
  have hd := (CrownF4.encode (w.toAdd.2 1)).isLt
  unfold CrownF4.pack4
  omega

def centerCols (q : CrownF4.Q) (j : Fin 35) : Nat :=
  baseField ⟨j.val + 3, by omega⟩ (CrownF4.crownKey q)

def shiftCols (q : CrownF4.Q) (i : Fin 3) : Nat :=
  baseField ⟨i.val, by omega⟩ (CrownF4.crownKey q)

theorem cols_fix (q : CrownF4.Q) :
    combine markedDirection (List.ofFn (centerCols q)) = markedDirection := by
  rw [combine_marked]
  exact block_coverage _ _ _ _ _ _ (by decide)
    (direction_block (rowIndex (CrownF4.crownKey q).2)) _ (first_key_lt q)

def point (q : CrownF4.Q) : K →* K :=
  fixedPointHom B table_ok markedDirection direction_ok
    (centerCols q) (shiftCols q) (cols_fix q)

def baseHom : K →* LabelledWreath CrownF4.Q K := embedBase point

def labels (i : Fin 3) (q : CrownF4.Q) : K :=
  let v := liftField i (CrownF4.crownKey q)
  unpack B table_ok (v % 8) (v / 8)

def endpoints : Fin 3 → CrownF4.Q := ![CrownF4.lift3, CrownF4.lift5, CrownF4.markX]

def lift (i : Fin 3) : LabelledWreath CrownF4.Q K :=
  ofLeft (endpoints i) (labels i)

theorem lift_order_eight : orderOf (lift 2) = 8 := by
  apply order_eight_of_two_left_labels CrownF4.markX (labels 2)
  · exact CrownF4.good_pow_two _ CrownF4.markX_good
  · unfold labels
    rw [CrownF4.identity_key]
    have hz : liftField 2 (0, 65) = 0 := by decide +kernel
    rw [hz]
    exact unpack_zero _ _
  · unfold labels
    rw [CrownF4.markX_key]
    let v := liftField 2 (65, 65)
    apply unpack_sq_ne_one B table_ok (v % 8) (v / 8) (Nat.mod_lt _ (by decide))
      ⟨22, by decide⟩
    decide +kernel
  · exact kernel_four _ _


def fromPacked (v : Nat) : K := unpack B table_ok (v % 8) (v / 8)

def phiField (v : Nat) (p : Nat × Nat) : Nat :=
  let cols : Fin 35 → Nat := fun j => baseField ⟨j.val + 3, by omega⟩ p
  let shifts : Fin 3 → Nat := fun i => baseField ⟨i.val, by omega⟩ p
  v % 8 + 8 * (combine (v / 8) (List.ofFn cols) ^^^ combine (v % 8) (List.ofFn shifts))

theorem shiftMap_packed (cols : Fin 3 → Nat) (a : Nat) :
    shiftMap cols (low a) = central (combine a (List.ofFn cols)) := by
  funext j
  change (∑ i : Fin 3, bit (a.testBit i) * bit ((cols i).testBit j)) =
    bit ((combine a (List.ofFn cols)).testBit j)
  rw [combine_spec, coeff_ofFn]

theorem point_fromPacked (q : CrownF4.Q) (v : Nat) :
    point q (fromPacked v) = fromPacked (phiField v (CrownF4.crownKey q)) := by
  let z := combine (v/8) (List.ofFn (centerCols q)) ^^^
    combine (v%8) (List.ofFn (shiftCols q))
  have hz : phiField v (CrownF4.crownKey q) = v%8 + 8*z := rfl
  change (⟨low (v%8), G0PackedCoordinate.centerMap (centerCols q) (central (v/8)) +
        shiftMap (shiftCols q) (low (v%8))⟩ : K) = _
  rw [G0PackedCoordinate.centerMap_spec, shiftMap_packed, ← central_xor]
  unfold fromPacked
  rw [hz, show (v%8 + 8*z)%8 = v%8 by omega,
    show (v%8 + 8*z)/8 = z by omega]
  rfl

theorem toLeft_baseHom (v : Nat) (q : CrownF4.Q) :
    toLeft (baseHom (fromPacked v)) q = fromPacked (phiField v (CrownF4.crownKey q)) := by
  change toLeft (ofLeft 1 (fun r => point r (fromPacked v))) q = _
  rw [toLeft_ofLeft, point_fromPacked]

end Lucchini.ActualG0Data
