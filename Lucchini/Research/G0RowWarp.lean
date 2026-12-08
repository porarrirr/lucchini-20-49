module

public import Lucchini.Research.G0CertificateLanes

@[expose] public section

namespace Lucchini.G0RowWarp

open G0CertificateLanes

@[simp] theorem field_and (width a b i : Nat) :
    field width (a &&& b) i = field width a i &&& field width b i := by
  unfold field
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem field_right (width a i d : Nat) :
    field width (a >>> (width*d)) i = field width a (i+d) := by
  unfold field
  rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (width*i) (width*d)]

theorem field_left (width a i d : Nat) :
    field width (a <<< (width*d)) i = if d ≤ i then field width a (i-d) else 0 := by
  by_cases h : d ≤ i
  · simp only [h, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hk : k < width
    · have hw : width*d ≤ width*i := Nat.mul_le_mul_left width h
      have hh : width*d ≤ width*i + k := by omega
      have he : width*i + k - width*d = width*(i-d)+k := by
        rw [Nat.mul_sub_left_distrib]
        omega
      simp [hk, hh, he]
    · simp [hk]
  · simp only [h, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Nat.zero_testBit]
    by_cases hk : k < width
    · have he : width*i + width ≤ width*d := by
        have := Nat.mul_le_mul_left width (show i+1 ≤ d by omega)
        rwa [Nat.mul_succ] at this
      have hh : ¬ width*d ≤ width*i + k := by omega
      simp [hk, hh]
    · simp [hk]

structure Stage where
  delta : Nat
  fromAbove : Nat
  fromBelow : Nat
  unchanged : Nat

def Stage.apply (s : Stage) (w : Nat) : Nat :=
  ((w >>> (35*s.delta)) &&& s.fromAbove) ^^^
  ((w <<< (35*s.delta)) &&& s.fromBelow) ^^^ (w &&& s.unchanged)

def Stage.input (s : Stage) (i : Nat) : Nat :=
  if field 35 s.fromAbove i ≠ 0 then i+s.delta
  else if field 35 s.fromBelow i ≠ 0 then i-s.delta else i

def Stage.validAt (s : Stage) (i : Nat) : Bool :=
  let a := field 35 s.fromAbove i
  let b := field 35 s.fromBelow i
  let c := field 35 s.unchanged i
  let mask := 2^35-1
  ((a == mask && b == 0 && c == 0 && i+s.delta < 256) ||
   (a == 0 && b == mask && c == 0 && s.delta ≤ i) ||
   (a == 0 && b == 0 && c == mask)) && i < 256

theorem Stage.field_apply (s : Stage) (w i : Nat) (hs : s.validAt i = true) :
    field 35 (s.apply w) i = field 35 w (s.input i) := by
  simp only [Stage.validAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hs
  simp only [Stage.apply, field_xor, field_and, field_right, field_left, Stage.input]
  have keep (x : Nat) : field 35 w x &&& (2^35-1) = field 35 w x :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (field_lt _ _ _)
  rcases hs.1 with (⟨⟨⟨a,b⟩,c⟩,hd⟩ | ⟨⟨⟨a,b⟩,c⟩,hd⟩) | ⟨⟨a,b⟩,c⟩
  · simp [a, b, c, keep]
  · simp [a, b, c, hd, keep]
  · simp [a, b, c, keep]

def warp (stages : List Stage) (w : Nat) : Nat :=
  stages.foldr Stage.apply w

def input (stages : List Stage) (i : Nat) : Nat :=
  stages.foldl (fun i st => st.input i) i

def valid (stages : List Stage) (i : Nat) : Bool :=
  match stages with
  | [] => true
  | s :: ss => s.validAt i && valid ss (s.input i)

theorem field_warp (stages : List Stage) (w i : Nat) (hs : valid stages i = true) :
    field 35 (warp stages w) i = field 35 w (input stages i) := by
  induction stages generalizing i with
  | nil => rfl
  | cons s ss ih =>
    change s.validAt i && valid ss (s.input i) = true at hs
    rw [Bool.and_eq_true] at hs
    have h := hs
    rw [show warp (s::ss) w = s.apply (warp ss w) from rfl, s.field_apply _ _ h.1]
    exact ih _ h.2

end Lucchini.G0RowWarp
