module

public import Lucchini.Research.PackedBinaryExec
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lucchini.PackedBinaryRows

/-- Interpret a Boolean coefficient in the prime field. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

@[simp] theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

/-- The corresponding dot product in a single coordinate. -/
def coeff (mask : Nat) (cols : List Nat) (j : Nat) : ZMod 2 :=
  ((cols.zipIdx).map fun (c, i) => bit (mask.testBit i) * bit (c.testBit j)).sum

theorem coeff_cons (m c : Nat) (cs : List Nat) (j : Nat) :
    coeff m (c :: cs) j =
      bit (m.testBit 0) * bit (c.testBit j) + coeff (m >>> 1) cs j := by
  unfold coeff
  simp only [List.zipIdx_cons', List.map_cons, List.sum_cons]
  congr 1
  simp [List.map_map, Function.comp_def, Nat.testBit_shiftRight, Nat.add_comm]

/-- The packed-column representation computes an ordinary finite dot product. -/
theorem coeff_ofFn {n : Nat} (m : Nat) (cols : Fin n → Nat) (j : Nat) :
    coeff m (List.ofFn cols) j = ∑ i : Fin n, bit (m.testBit i) * bit ((cols i).testBit j) := by
  induction n generalizing m with
  | zero => simp [coeff]
  | succ n ih =>
      rw [List.ofFn_succ, coeff_cons, ih, Fin.sum_univ_succ]
      simp [Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm]

/-- The executable packed XOR implements the mathematical dot product. -/
theorem combine_spec (m : Nat) (cs : List Nat) (j : Nat) :
    bit ((combine m cs).testBit j) = coeff m cs j := by
  induction cs generalizing m with
  | nil => simp [combine, coeff]
  | cons c cs ih =>
    have hd : m / 2 = m >>> 1 := by simp [Nat.shiftRight_eq_div_pow]
    rw [combine, hd, coeff_cons, Nat.testBit_xor, bit_xor, ih, Nat.testBit_zero]
    by_cases h : m % 2 = 1 <;> simp [h, bit]

/-- Coordinatewise cancellation of three dot products from one natural-number check. -/
theorem three_coeff_of_packed_zero (a b c : Nat) (xs ys zs : List Nat)
    (h : (combine a xs ^^^ combine b ys ^^^ combine c zs) = 0) (j : Nat) :
    coeff a xs j + coeff b ys j + coeff c zs j = 0 := by
  simpa only [Nat.testBit_xor, bit_xor, combine_spec, Nat.zero_testBit, bit_false]
    using congrArg (fun n : Nat => bit (n.testBit j)) h

/-- If the executable block check succeeds, every expanded matrix entry vanishes
over the binary field. This theorem does not assume a width for the packed words. -/
theorem checkRows_sound {n : Nat} (xs ys zs : Fin n → Nat)
    (rows : List (Nat × Nat × Nat))
    (h : checkRows (List.ofFn xs) (List.ofFn ys) (List.ofFn zs) rows = true)
    (a b c j : Nat) (hr : (a, b, c) ∈ rows) :
    (∑ i : Fin n, bit (a.testBit i) * bit ((xs i).testBit j)) +
    (∑ i : Fin n, bit (b.testBit i) * bit ((ys i).testBit j)) +
    (∑ i : Fin n, bit (c.testBit i) * bit ((zs i).testBit j)) = 0 := by
  have hp := List.all_eq_true.mp h (a, b, c) hr
  have hz : combine a (List.ofFn xs) ^^^ combine b (List.ofFn ys) ^^^
      combine c (List.ofFn zs) = 0 := beq_iff_eq.mp hp
  simpa only [coeff_ofFn] using three_coeff_of_packed_zero a b c
    (List.ofFn xs) (List.ofFn ys) (List.ofFn zs) hz j

/-- The six ordered mixed-position pairings of a fourfold norm vanish
when its packed suffix row passes the three-table check. -/
theorem fourfold_mixed_of_check {n : Nat} (xs ys zs : Fin n → Nat)
    (rows : List (Nat × Nat × Nat))
    (h : checkRows (List.ofFn xs) (List.ofFn ys) (List.ofFn zs) rows = true)
    (u₁ u₂ u₃ j : Nat) (hr : (u₁ ^^^ u₂ ^^^ u₃, u₂ ^^^ u₃, u₃) ∈ rows) :
    (∑ i : Fin n, bit (u₁.testBit i) * bit ((xs i).testBit j)) +
    (∑ i : Fin n, bit (u₂.testBit i) * bit ((xs i).testBit j)) +
    (∑ i : Fin n, bit (u₃.testBit i) * bit ((xs i).testBit j)) +
    (∑ i : Fin n, bit (u₂.testBit i) * bit ((ys i).testBit j)) +
    (∑ i : Fin n, bit (u₃.testBit i) * bit ((ys i).testBit j)) +
    (∑ i : Fin n, bit (u₃.testBit i) * bit ((zs i).testBit j)) = 0 := by
  have hm := checkRows_sound xs ys zs rows h _ _ _ j hr
  simp only [Nat.testBit_xor, bit_xor, add_mul, Finset.sum_add_distrib] at hm
  simpa only [add_assoc] using hm

end Lucchini.PackedBinaryRows
