module

public import Lucchini.Research.G0Normalizer

@[expose] public section

namespace Lucchini.G0PackedNormalizer

open CrownG0Packing PackedBinaryRows G0PackedCoordinate G0FixedDirection

def highImage (shifts cols : List Nat) (a u : Nat) : Nat :=
  combine u cols ^^^ combine a shifts

theorem shiftMap_spec (cols : Fin 3 → Nat) (a : Nat) :
    shiftMap cols (low a) = central (combine a (List.ofFn cols)) := by
  funext j
  exact ((combine_spec a (List.ofFn cols) j).trans (coeff_ofFn a cols j)).symm

theorem coordinate_high (B : Nat → Nat → Nat) (h : checkTable B = true)
    (d : Nat) (hd : checkDirection B d = true) (cols : Fin 35 → Nat) (s : Fin 3 → Nat)
    (hc : combine d (List.ofFn cols) = d) (a u : Nat) :
    fixedPointHom B h d hd cols s hc (unpack B h a u) =
      unpack B h a (highImage (List.ofFn s) (List.ofFn cols) a u) := by
  apply BinaryCocycleGroup.ext
  · rfl
  · change centerMap cols (central u) + shiftMap s (low a) = _
    rw [centerMap_spec, shiftMap_spec, ← central_xor]
    rfl

theorem field35_combine (m : Nat) (cols : List Nat) (i : Nat) :
    field35 (combine m cols) i = combine m (cols.map (fun x => field35 x i)) := by
  induction cols generalizing m with
  | nil => simp [combine, field35]
  | cons a cs ih =>
    simp only [combine, List.map_cons, field35_xor, ih]
    split <;> simp [field35]

/-- A block equation is sufficient for every coordinate equality in it. -/
theorem block_high_test (lhs correction : Nat) (s c : List Nat) (a u i : Nat)
    (h : lhs = highImage s c a u ^^^ correction) :
    field35 lhs i =
      highImage (s.map (fun v => field35 v i)) (c.map (fun v => field35 v i)) a u ^^^
        field35 correction i := by
  simpa only [highImage, field35_xor, field35_combine] using
    congrArg (fun v => field35 v i) h

/-- Equal low labels and one high XOR match imply the local normalizer
equation, including the noncommutative correction from the marked lift. -/
theorem local_normalizer (B : Nat → Nat → Nat) (h : checkTable B = true)
    (r t a u v : Nat) (hr : r < 8) (ha : a < 8)
    (hEq : u = v ^^^ (B r a ^^^ B a r)) :
    unpack B h r t * unpack B h a u =
      unpack B h a v * unpack B h r t := by
  rw [unpack_mul B h _ _ _ _ hr ha, unpack_mul B h _ _ _ _ ha hr,
    Nat.xor_comm r a, hEq]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor]
  generalize (B r a).testBit j = p, (B a r).testBit j = q, t.testBit j = s, v.testBit j = w
  cases p <;> cases q <;> cases s <;> cases w <;> rfl

/-- The concrete arithmetic criterion for two parity-fixing
coordinate maps at vertices `q` and `g*q`. -/
theorem fixed_hom_normalizer_point (B : Nat → Nat → Nat) (h : checkTable B = true)
    (d : Nat) (hd : checkDirection B d = true)
    (c c' : Fin 35 → Nat) (s s' : Fin 3 → Nat)
    (hc : combine d (List.ofFn c) = d) (hc' : combine d (List.ofFn c') = d)
    (r t a u v : Nat) (hr : r < 8) (ha : a < 8)
    (he : highImage (List.ofFn s) (List.ofFn c) a u =
      highImage (List.ofFn s') (List.ofFn c') a v ^^^ (B r a ^^^ B a r)) :
    unpack B h r t * fixedPointHom B h d hd c s hc (unpack B h a u) =
      fixedPointHom B h d hd c' s' hc' (unpack B h a v) * unpack B h r t := by
  rw [coordinate_high, coordinate_high]
  exact local_normalizer B h _ _ _ _ _ hr ha he

end Lucchini.G0PackedNormalizer
