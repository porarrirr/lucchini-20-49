module

public import Lucchini.Research.CrownF4Span
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

namespace Lucchini.CrownF4

def mark5b : H := ⟨rawMatrix ((omegaF+1),1,omegaF,1), by rw [rawMatrix_det]; decide⟩

theorem mark5b_pow : mark5b^5 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change rawMatrix ((omegaF+1),1,omegaF,1) ^ 5 = 1
  rw [← rawMatrix_pow, (by decide : rawPow ((omegaF+1),1,omegaF,1) 5 = rawOne), rawMatrix_one]

def rawKey (r : Raw) : Nat :=
  (encode r.1).val + 4*(encode r.2.1).val +
    16*(encode r.2.2.1).val + 64*(encode r.2.2.2).val

/-- Short positive words for the determinant-one raw matrices. -/
def wordFor (r : Raw) : List Bool :=
  match rawKey r with
  | 20 => [true, true, true, false, false, false, true]
  | 21 => [true, false]
  | 22 => [false, false, false, false]
  | 23 => [false, true, true, true, false, false]
  | 44 => [false, false, true]
  | 45 => [true, false, false, false, false, true]
  | 46 => [false, true, true, true, true]
  | 47 => [true, true, false, false]
  | 56 => [false, false, true, true, true, true, false]
  | 57 => [false, false, false, true, true]
  | 58 => [false, true, false, false, false, false]
  | 59 => [true, true, true]
  | 65 => []
  | 69 => [false, true, true, true, false, false, false]
  | 73 => [true, true, false, false, false, false, true]
  | 77 => [true, false, false]
  | 81 => [false, false, true, true, true, false, false]
  | 84 => [false, true, false, false]
  | 91 => [false, false, false, false, true, false]
  | 94 => [true, true, true, false, false, false]
  | 97 => [false, true, true, true, false, false, false, true]
  | 103 => [true]
  | 106 => [false, false, false]
  | 108 => [false, true, true, true, false]
  | 113 => [false, true, false]
  | 118 => [false, false, true, true, true, false]
  | 120 => [true, true, true, false, false]
  | 127 => [false, false, false, false, true]
  | 131 => [false, false, false, false, true, true]
  | 135 => [false, false, true, false]
  | 139 => [true, true, false, false, false]
  | 143 => [false, true, true, true, true, false]
  | 147 => [true, false, false, false]
  | 148 => [false]
  | 154 => [true, false, false, false, false, true, true]
  | 157 => [false, false, true, true]
  | 163 => [false, true, true, true]
  | 166 => [true, false, false, false, true, true, true]
  | 169 => [false, false]
  | 172 => [true, false, false, false, false]
  | 179 => [true, true, true, true, false, false]
  | 181 => [true, true, false, false, false, true]
  | 184 => [false, false, false, true, false]
  | 190 => [true, true, false]
  | 194 => [true, true, true, false]
  | 198 => [false, true]
  | 202 => [false, false, true, true, true]
  | 206 => [true, false, false, false, true]
  | 210 => [false, false, true, true, true, true]
  | 212 => [true, false, false, false, true, true]
  | 217 => [false, true, false, false, false]
  | 223 => [false, true, true]
  | 226 => [true, true, false, false, false, false]
  | 229 => [true, true, true, true]
  | 235 => [false, true, true, true, true, false, false]
  | 236 => [false, false, false, true, true, true]
  | 242 => [false, false, false, true]
  | 247 => [false, false, false, true, true, true, false]
  | 248 => [true, true]
  | 253 => [true, true, true, true, false]
  | _ => []

def evalRawWord : List Bool → Raw
  | [] => rawOne
  | b :: w => rawMul (if b then ((omegaF+1),1,omegaF,1) else (0,1,1,omegaF)) (evalRawWord w)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem raw_word_verified (r : Raw) (hr : rawDet r = 1) : evalRawWord (wordFor r) = r :=
  (by decide : ∀ a : Raw, rawDet a = 1 → evalRawWord (wordFor a) = a) r hr

def evalHWord : List Bool → H
  | [] => 1
  | b :: w => (if b then mark5b else mark5) * evalHWord w

theorem matrix_evalWord (w : List Bool) :
    rawMatrix (evalRawWord w) = (evalHWord w : Mat) := by
  induction w with
  | nil => exact rawMatrix_one
  | cons b w ih =>
    cases b
    · change rawMatrix (rawMul (0,1,1,omegaF) (evalRawWord w)) =
        ((mark5 * evalHWord w : H) : Mat)
      rw [rawMatrix_mul, ih, Matrix.SpecialLinearGroup.coe_mul]
      rfl
    · change rawMatrix (rawMul (omegaF+1,1,omegaF,1) (evalRawWord w)) =
        ((mark5b * evalHWord w : H) : Mat)
      rw [rawMatrix_mul, ih, Matrix.SpecialLinearGroup.coe_mul]
      rfl

theorem two_fifth_powers_generate :
    Subgroup.closure ({mark5, mark5b} : Set H) = ⊤ := by
  let L := Subgroup.closure ({mark5, mark5b} : Set H)
  have hword (w : List Bool) : evalHWord w ∈ L := by
    induction w with
    | nil => exact L.one_mem
    | cons b w ih =>
      change (if b then mark5b else mark5) * evalHWord w ∈ L
      apply L.mul_mem _ ih
      cases b
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
  apply top_unique
  intro h _
  have hr := raw_word_verified (slRawEquiv h).val (slRawEquiv h).property
  have hmat : rawMatrix (slRawEquiv h).val = (h : Mat) :=
    congrArg (fun a : H => (a : Mat)) (slRawEquiv.left_inv h)
  have heval : evalHWord (wordFor (slRawEquiv h).val) = h := by
    apply Subtype.ext
    rw [← matrix_evalWord, hr, hmat]
  rw [← heval]
  exact hword _

theorem no_small_index (L : Subgroup H) (hidx : L.index ≤ 4) : L = ⊤ := by
  let K := L.normalCore
  let π : H →* H ⧸ K := QuotientGroup.mk' K
  have hd : Nat.card (H ⧸ K) ∣ Nat.factorial L.index :=
    L.index_normalCore_dvd_factorial_index
  have hn : ¬ 5 ∣ Nat.factorial L.index :=
    (by decide : ∀ i : Fin 5, ¬ 5 ∣ Nat.factorial i.val) ⟨L.index, by omega⟩
  have hf (h : H) (hh : h^5=1) : h ∈ K := by
    have hπ : (π h)^5=1 := by rw [← map_pow, hh, map_one]
    have h5 : orderOf (π h) ∣ 5 := orderOf_dvd_of_pow_eq_one hπ
    have hfact : orderOf (π h) ∣ Nat.factorial L.index := (orderOf_dvd_natCard _).trans hd
    have ho : orderOf (π h) = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with h₁ | h₅
      · exact h₁
      · exact False.elim (hn (h₅ ▸ hfact))
    exact (QuotientGroup.eq_one_iff h).mp (orderOf_eq_one_iff.mp ho)
  have hle : Subgroup.closure ({mark5, mark5b} : Set H) ≤ L := by
    rw [Subgroup.closure_le]
    rintro h (rfl|rfl)
    · exact L.normalCore_le (hf mark5 mark5_pow)
    · exact L.normalCore_le (hf mark5b mark5b_pow)
  rw [two_fifth_powers_generate] at hle
  exact top_unique hle

theorem subgroup_exponent_fifteen_top (L : Subgroup H)
    (hL : 15 ∣ Monoid.exponent L) : L = ⊤ := by
  have hc : 15 ∣ Nat.card L := hL.trans Group.exponent_dvd_nat_card
  have hge : 15 ≤ Nat.card L := Nat.le_of_dvd Nat.card_pos hc
  have hi := Nat.mul_le_mul_right L.index hge
  rw [L.card_mul_index, Nat.card_eq_fintype_card, card_sl] at hi
  exact no_small_index L (by omega)

/-- A subgroup of the crown having exponent divisible by 15 and containing a
good translation is the entire crown. -/
theorem full_of_exponent_fifteen_and_good (L : Subgroup Q)
    (hL : 15 ∣ Monoid.exponent L) (hgood : ∃ q ∈ L, good q) : L = ⊤ := by
  let n := Monoid.exponent (L.map projection)
  have hd : Monoid.exponent L ∣ n*2 := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro y
    apply Subtype.ext
    change y.val ^ (n*2) = 1
    rw [pow_mul]
    have hr : (y.val ^ n).right = 1 := by
      change projection (y.val ^ n) = 1
      rw [map_pow]
      exact Subgroup.pow_exponent_eq_one (show projection y.val ∈ L.map projection from
        ⟨y.val,y.property,rfl⟩)
    have he : y.val ^ n = SemidirectProduct.inl ((y.val ^ n).left) :=
      SemidirectProduct.ext rfl hr
    rw [he, ← map_pow, translation_pow_two, map_one]
  have h15n : 15 ∣ n := (by decide : Nat.Coprime 15 2).dvd_of_dvd_mul_right (hL.trans hd)
  have hp : L.map projection = ⊤ := subgroup_exponent_fifteen_top _ h15n
  obtain ⟨q,hq,hg⟩ := hgood
  exact full_of_projection_and_good L hp q hq hg

theorem mark5b_conj : mark5b = mark3 * mark5 * mark3⁻¹ := by
  have hp : mark3 ^ 2 * mark3 = 1 := by rw [← pow_succ]; exact mark3_pow
  have hi : mark3 ^ 2 = mark3⁻¹ := eq_inv_of_mul_eq_one_left hp
  rw [← hi]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_pow]
  change rawMatrix (omegaF+1,1,omegaF,1) =
    rawMatrix (0,1,1,1) * rawMatrix (0,1,1,omegaF) * rawMatrix (0,1,1,1) ^ 2
  rw [← rawMatrix_pow, ← rawMatrix_mul, ← rawMatrix_mul]
  exact congrArg rawMatrix
    (by decide : (omegaF+1,1,omegaF,1) =
      rawMul (rawMul (0,1,1,1) (0,1,1,omegaF)) (rawPow (0,1,1,1) 2))

/-- The three actual marks in the certificate generate the crown. -/
theorem certificate_marks_generate :
    Subgroup.closure ({markX, lift3, lift5} : Set Q) = ⊤ := by
  let L := Subgroup.closure ({markX, lift3, lift5} : Set Q)
  have p3 : mark3 ∈ L.map projection :=
    ⟨lift3, Subgroup.subset_closure (by simp), rfl⟩
  have p5 : mark5 ∈ L.map projection :=
    ⟨lift5, Subgroup.subset_closure (by simp), rfl⟩
  have p5b : mark5b ∈ L.map projection := by
    rw [mark5b_conj]
    exact (L.map projection).mul_mem ((L.map projection).mul_mem p3 p5)
      ((L.map projection).inv_mem p3)
  have hp : L.map projection = ⊤ := by
    apply top_unique
    rw [← two_fifth_powers_generate, Subgroup.closure_le]
    rintro a (rfl|rfl)
    · exact p5
    · exact p5b
  exact full_of_projection_and_good L hp markX (Subgroup.subset_closure (by simp)) markX_good

end Lucchini.CrownF4
