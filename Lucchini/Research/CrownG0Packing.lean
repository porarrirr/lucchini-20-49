module

public import Lucchini.Research.BinaryCocycleGroup
public import Lucchini.Research.PackedBinaryRows

@[expose] public section

namespace Lucchini.CrownG0Packing

open PackedBinaryRows

abbrev V := Fin 3 → ZMod 2
abbrev Z := Fin 35 → ZMod 2

def enc3 (x : V) : Nat := (x 0).val + 2*(x 1).val + 4*(x 2).val

theorem enc3_lt (x : V) : enc3 x < 8 := by
  have h0 := (x 0).val_lt
  have h1 := (x 1).val_lt
  have h2 := (x 2).val_lt
  unfold enc3
  omega

@[simp] theorem enc3_zero : enc3 0 = 0 := by decide

theorem enc3_add (x y : V) : enc3 (x+y) = enc3 x ^^^ enc3 y :=
  (by decide : ∀ a b : V, enc3 (a+b) = enc3 a ^^^ enc3 b) x y

def central (n : Nat) : Z := fun i => bit (n.testBit i)

@[simp] theorem central_zero : central 0 = 0 := by
  funext i
  simp [central]

theorem central_xor (s t : Nat) : central (s ^^^ t) = central s + central t := by
  funext i
  simp [central, bit_xor]

/-- Only 8×8×8 tests are needed for the cocycle identity; the central
values use 35 packed bits rather than enumeration of the center. -/
def checkTable (B : Nat → Nat → Nat) : Bool :=
  (List.range 8).all fun a =>
    (B 0 a == 0) && (B a 0 == 0) &&
    (List.range 8).all fun b =>
      (List.range 8).all fun c =>
        (B a b ^^^ B (a ^^^ b) c) == (B b c ^^^ B a (b ^^^ c))

def cocycleOfCheck (B : Nat → Nat → Nat) (h : checkTable B = true) : BinaryCocycle V Z where
  eval a b := central (B (enc3 a) (enc3 b))
  zero_left y := by
    simp only [checkTable, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at h
    rw [enc3_zero, (h _ (enc3_lt y)).1.1, central_zero]
  zero_right x := by
    simp only [checkTable, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at h
    rw [enc3_zero, (h _ (enc3_lt x)).1.2, central_zero]
  condition x y z := by
    simp only [checkTable, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at h
    simp only [enc3_add, ← central_xor]
    exact congrArg central ((h _ (enc3_lt x)).2 _ (enc3_lt y) _ (enc3_lt z))
  two_base x := by
    have h₂ : ∀ a : ZMod 2, a+a = 0 := by decide
    funext i
    exact h₂ (x i)
  two_center z := by
    have h₂ : ∀ a : ZMod 2, a+a = 0 := by decide
    funext i
    exact h₂ (z i)

abbrev Kernel (B : Nat → Nat → Nat) (h : checkTable B = true) :=
  BinaryCocycleGroup (cocycleOfCheck B h)

theorem kernel_four (B : Nat → Nat → Nat) (h : checkTable B = true) (x : Kernel B h) :
    x^4 = 1 := BinaryCocycleGroup.pow_four x

def low (n : Nat) : V := fun i => bit (n.testBit i)

theorem enc3_low_of_lt (n : Nat) (hn : n < 8) : enc3 (low n) = n :=
  (by decide : ∀ a : Fin 8, enc3 (low a.val) = a.val) ⟨n,hn⟩

def unpack (B : Nat → Nat → Nat) (h : checkTable B = true)
    (v z : Nat) : Kernel B h := ⟨low v, central z⟩

theorem unpack_mul (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a b s t : Nat) (ha : a < 8) (hb : b < 8) :
    unpack B h a s * unpack B h b t = unpack B h (a ^^^ b) (s ^^^ t ^^^ B a b) := by
  ext i
  · change bit (a.testBit i) + bit (b.testBit i) = bit ((a ^^^ b).testBit i)
    simp [bit_xor]
  · change (central s + central t + central (B (enc3 (low a)) (enc3 (low b)))) i =
      central (s ^^^ t ^^^ B a b) i
    rw [enc3_low_of_lt a ha, enc3_low_of_lt b hb, central_xor, central_xor]

theorem unpack_inv (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a s : Nat) (ha : a < 8) :
    (unpack B h a s)⁻¹ = unpack B h a (s ^^^ B a a) := by
  ext i
  · rfl
  · change (central s + central (B (enc3 (low a)) (enc3 (low a)))) i =
      central (s ^^^ B a a) i
    rw [enc3_low_of_lt a ha, central_xor]

theorem unpack_zero (B : Nat → Nat → Nat) (h : checkTable B = true) :
    unpack B h 0 0 = 1 := by
  ext i <;> simp [unpack, low]

theorem unpack_sq_ne_one (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a z : Nat) (ha : a < 8) (j : Fin 35) (hj : (B a a).testBit j = true) :
    (unpack B h a z)^2 ≠ 1 := by
  intro hz
  rw [pow_two, unpack_mul B h a a z z ha ha, Nat.xor_self, Nat.xor_self,
    Nat.zero_xor] at hz
  have ht := congrArg (fun x : Kernel B h => x.central j) hz
  change bit ((B a a).testBit j) = 0 at ht
  rw [hj] at ht
  exact (by decide : bit true ≠ 0) ht

end Lucchini.CrownG0Packing
