import Lucchini.Research.G0PackedLeftWord
import Mathlib.Tactic.Group

namespace Lucchini.G0BadOrbitCover

open CrownF4
open G0PackedLeftWord (complementCodes crownKey_coverage g0Marks g0Marks_key)

/-- Base-four words, low digit first. Digit zero is identity padding. -/
def markDigit (d : Nat) : Q :=
  if d = 1 then g0Marks 0 else if d = 2 then g0Marks 1
  else if d = 3 then g0Marks 2 else 1

def markDigitKey (d : Nat) : Nat × Nat :=
  if d = 1 then (0,84) else if d = 2 then (0,148)
  else if d = 3 then (65,65) else (0,65)

theorem markDigit_key (d : Nat) : crownKey (markDigit d) = markDigitKey d := by
  unfold markDigit markDigitKey
  by_cases h1 : d = 1
  · simp [h1, g0Marks_key]
  by_cases h2 : d = 2
  · simp [h2, g0Marks_key]
  by_cases h3 : d = 3
  · simp [h3, g0Marks_key]
  simp [h1, h2, h3, identity_key]

def evalWord : Nat → Nat → Q
  | 0, _ => 1
  | n+1, w => markDigit (w % 4) * evalWord n (w / 4)

def evalKey : Nat → Nat → Nat × Nat
  | 0, _ => (0,65)
  | n+1, w => mulKey (markDigitKey (w % 4)) (evalKey n (w / 4))

theorem evalWord_key (n w : Nat) : crownKey (evalWord n w) = evalKey n w := by
  induction n generalizing w with
  | zero => exact identity_key
  | succ n ih =>
    change crownKey (markDigit (w % 4) * evalWord n (w / 4)) =
      mulKey (markDigitKey (w % 4)) (evalKey n (w / 4))
    rw [← mulKey_spec, markDigit_key, ih]

def rowOK (reps : Nat → Nat) (q : Nat × Nat) (row : Nat) : Bool :=
  if badKey q && !(q == (0,65)) then
    let j := row % 32
    let s := evalKey 8 (row / 32)
    let r := evalKey 13 (reps (j-1))
    decide (0 < j ∧ j ≤ 21 ∧ mulKey q s = mulKey s r)
  else true

def shardOK (reps : Nat → Nat) (table : Nat → Nat → Nat) (h : Nat) : Bool :=
  (List.range 256).all fun u => rowOK reps (u,h) (table h u)

theorem row_sound (reps : Nat → Nat) (x : Q) (row : Nat)
    (hx : x ≠ 1) (hb : x^4 = 1 ∧ ¬ good x)
    (hc : rowOK reps (crownKey x) row = true) :
    ∃ j < 21, ∃ s : Q, x*s = s*evalWord 13 (reps j) := by
  have hk : (crownKey x == (0,65)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact hx (crownKey_injective ((beq_iff_eq.mp he).trans identity_key.symm))
  have hb' := (badKey_spec x).2 hb
  simp only [rowOK, hb', hk, Bool.not_false, Bool.and_true, ite_true, decide_eq_true_eq] at hc
  obtain ⟨hp, hl, he⟩ := hc
  refine ⟨row % 32 - 1, by omega, evalWord 8 (row / 32), crownKey_injective ?_⟩
  rw [← mulKey_spec, ← mulKey_spec, evalWord_key, evalWord_key]
  exact he

theorem cover (reps : Nat → Nat) (table : Nat → Nat → Nat)
    (checks : ∀ h ∈ complementCodes, shardOK reps table h = true)
    (x : Q) (hx : x ≠ 1) (hb : x^4 = 1 ∧ ¬ good x) :
    ∃ j < 21, ∃ s : Q, x*s = s*evalWord 13 (reps j) := by
  obtain ⟨hu, hh⟩ := crownKey_coverage x
  have hc := checks _ hh
  simp only [shardOK, List.all_eq_true, List.mem_range] at hc
  exact row_sound reps x _ hx hb (hc _ hu)

theorem pow_four_of_cover {G : Type*} [Group G] (p : G →* Q)
    (onto : Function.Surjective p) (reps : Nat → Nat) (x : G)
    (hr : ∀ j < 21, ∀ y : G, p y = evalWord 13 (reps j) → y^4 = 1)
    (hc : ∃ j < 21, ∃ s : Q, (p x)*s = s*evalWord 13 (reps j)) :
    x^4 = 1 := by
  obtain ⟨j, hj, s, hs⟩ := hc
  obtain ⟨g, hg⟩ := onto s
  have hp : p (g⁻¹*x*g) = evalWord 13 (reps j) := by
    simp only [map_mul, map_inv, hg, mul_assoc]
    rw [hs, inv_mul_cancel_left]
  have h4 := hr j hj (g⁻¹*x*g) hp
  have hg' : (MulAut.conj g⁻¹) x = g⁻¹*x*g := by simp
  apply (MulAut.conj g⁻¹).injective
  rw [map_pow, hg', h4, map_one]

end Lucchini.G0BadOrbitCover
