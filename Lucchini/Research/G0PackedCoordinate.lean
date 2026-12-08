module

public import Lucchini.Research.G0CoordinateHom
public import Lucchini.Research.CrownG0Packing

@[expose] public section

namespace Lucchini.G0PackedCoordinate

open CrownG0Packing PackedBinaryRows

def centerMap (cols : Fin 35 → Nat) : Z →+ Z where
  toFun x j := ∑ i : Fin 35, x i * bit ((cols i).testBit j)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_mul, Finset.sum_add_distrib]

theorem centerMap_spec (cols : Fin 35 → Nat) (a : Nat) :
    centerMap cols (CrownG0Packing.central a) =
      CrownG0Packing.central (combine a (List.ofFn cols)) := by
  funext j
  exact ((combine_spec a (List.ofFn cols) j).trans (coeff_ofFn a cols j)).symm

abbrev Packet := Nat × Nat

def pmul (B : Nat → Nat → Nat) (x y : Packet) : Packet :=
  (x.1 ^^^ y.1, x.2 ^^^ y.2 ^^^ B x.1 y.1)

def readPacket (B : Nat → Nat → Nat) (h : checkTable B = true) (x : Packet) :
    Kernel B h := unpack B h x.1 x.2

/-- Eight parity representatives and a linear center table suffice. -/
def checkPoint (B : Nat → Nat → Nat) (ls : Nat → Packet) (cols : List Nat) : Bool :=
  (ls 0 == (0,0)) && (List.range 8).all (fun a =>
    ((ls a).1 < 8) && (List.range 8).all (fun b =>
      pmul B (ls a) (ls b) == pmul B (ls (a ^^^ b)) (0, combine (B a b) cols)))

theorem checkedPoint_mul (B : Nat → Nat → Nat) (h : checkTable B = true)
    (ls : Nat → Packet) (cols : Fin 35 → Nat) (hf : checkPoint B ls (List.ofFn cols) = true)
    (a b : V) :
    readPacket B h (ls (enc3 a)) * readPacket B h (ls (enc3 b)) =
      readPacket B h (ls (enc3 (a+b))) *
        G0CoordinateHom.central (centerMap cols ((cocycleOfCheck B h).eval a b)) := by
  simp only [checkPoint, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range,
    decide_eq_true_eq] at hf
  have ha := (hf.2 _ (enc3_lt a)).1
  have hb := (hf.2 _ (enc3_lt b)).1
  have hab := (hf.2 _ (enc3_lt (a+b))).1
  have hp := (hf.2 _ (enc3_lt a)).2 _ (enc3_lt b)
  have hc : (cocycleOfCheck B h).eval a b = CrownG0Packing.central (B (enc3 a) (enc3 b)) := rfl
  rw [hc, centerMap_spec]
  have hdecode (w v : Packet) (hw : w.1 < 8) (hv : v.1 < 8) :
      readPacket B h w * readPacket B h v = readPacket B h (pmul B w v) :=
    unpack_mul B h _ _ _ _ hw hv
  have he (z : Nat) : G0CoordinateHom.central (CrownG0Packing.central z) =
      readPacket B h (0,z) := by
    apply BinaryCocycleGroup.ext
    · funext i
      simp [G0CoordinateHom.central, readPacket, unpack, low]
    · rfl
  rw [he]
  rw [hdecode _ _ ha hb, hdecode _ _ hab (Nat.zero_lt_succ 7), enc3_add, hp]

def pointHom (B : Nat → Nat → Nat) (h : checkTable B = true)
    (ls : Nat → Packet) (cols : Fin 35 → Nat) (hf : checkPoint B ls (List.ofFn cols) = true) :
    Kernel B h →* Kernel B h :=
  G0CoordinateHom.ofTable (fun a => readPacket B h (ls (enc3 a))) (centerMap cols)
    (by
      rw [enc3_zero]
      have hz : ls 0 = (0,0) := by
        simp only [checkPoint, Bool.and_eq_true, beq_iff_eq] at hf
        exact hf.1
      rw [hz]
      exact unpack_zero B h)
    (checkedPoint_mul B h ls cols hf)

/-- Select the three exported parity basis images in ascending order. -/
def lowForms (B : Nat → Nat → Nat) (xs : Fin 3 → Packet) (w : Nat) : Packet :=
  let term (i : Fin 3) := if w.testBit i then xs i else (0,0)
  pmul B (pmul B (term 0) (term 1)) (term 2)

theorem pointHom_basis (B : Nat → Nat → Nat) (h : checkTable B = true)
    (ls : Nat → Packet) (cols : Fin 35 → Nat) (hf : checkPoint B ls (List.ofFn cols) = true)
    (a : V) :
    pointHom B h ls cols hf (⟨a,0⟩ : Kernel B h) =
      readPacket B h (ls (enc3 a)) := by
  change readPacket B h (ls (enc3 a)) * G0CoordinateHom.central (centerMap cols 0) = _
  rw [map_zero,G0CoordinateHom.central_zero,mul_one]

theorem pointHom_center (B : Nat → Nat → Nat) (h : checkTable B = true)
    (ls : Nat → Packet) (cols : Fin 35 → Nat) (hf : checkPoint B ls (List.ofFn cols) = true)
    (a : Nat) :
    pointHom B h ls cols hf (unpack B h 0 a) =
      unpack B h 0 (combine a (List.ofFn cols)) := by
  have hzero : low 0 = 0 := by funext i; simp [low]
  have hl : ls 0 = (0,0) := by
    simp only [checkPoint, Bool.and_eq_true, beq_iff_eq] at hf
    exact hf.1
  change readPacket B h (ls (enc3 (low 0))) *
    G0CoordinateHom.central (centerMap cols (CrownG0Packing.central a)) = _
  rw [hzero, enc3_zero, hl, centerMap_spec]
  have hu : readPacket B h (0,0) = 1 := unpack_zero B h
  rw [hu, one_mul]
  exact BinaryCocycleGroup.ext hzero.symm rfl

end Lucchini.G0PackedCoordinate
