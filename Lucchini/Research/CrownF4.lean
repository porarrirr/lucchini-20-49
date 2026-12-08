module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

namespace Lucchini.CrownF4

/-- The certificate encoding has basis 1, ω, with ω² = 1 + ω. -/
abbrev F := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (Nat.Prime 2) := ⟨by decide⟩

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

instance : Fintype F :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 1 1).symm

theorem add_self_eq_zero (x : F) : x + x = 0 :=
  (by decide : ∀ y : F, y + y = 0) x

/-- Coefficients in the polynomial basis, packed with the constant bit
least significant; this is the format used by the portable certificate. -/
def encode (x : F) : Fin 4 :=
  ⟨x.re.val + 2*x.im.val, by
    have h₀ := x.re.val_lt
    have h₁ := x.im.val_lt
    omega⟩

def decode (i : Fin 4) : F := ⟨i.val, ((i.val / 2 : ℕ) : ZMod 2)⟩

def encoding : F ≃ Fin 4 where
  toFun := encode
  invFun := decode
  left_inv := by decide
  right_inv := by decide

def certificateMul (a b : Nat) : Nat :=
  let z := (if b.testBit 0 then a else 0) ^^^ (if b.testBit 1 then a*2 else 0)
  if z.testBit 2 then z ^^^ 7 else z

theorem encode_add (a b : F) : (encode (a + b)).val = (encode a).val ^^^ (encode b).val :=
  (by decide : ∀ x y : F, (encode (x + y)).val = (encode x).val ^^^ (encode y).val) a b

theorem encode_mul (a b : F) :
    (encode (a * b)).val = certificateMul (encode a).val (encode b).val :=
  (by decide : ∀ x y : F, (encode (x * y)).val = certificateMul (encode x).val (encode y).val) a b


abbrev V := Fin 2 → F
abbrev H := Matrix.SpecialLinearGroup (Fin 2) F
abbrev W := Multiplicative (V × V)

/-- The action on two columns of the translation matrix. -/
def action : H →* MulAut W where
  toFun h := ((Matrix.SpecialLinearGroup.toLin' h).prodCongr
    (Matrix.SpecialLinearGroup.toLin' h)).toAddEquiv.toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro x
    change ((Matrix.SpecialLinearGroup.toLin' (1 : H)) x.toAdd.1,
      (Matrix.SpecialLinearGroup.toLin' (1 : H)) x.toAdd.2) = x.toAdd
    rw [map_one]
    rfl
  map_mul' h k := by
    apply MulEquiv.ext
    intro x
    change ((Matrix.SpecialLinearGroup.toLin' (h * k)) x.toAdd.1,
      (Matrix.SpecialLinearGroup.toLin' (h * k)) x.toAdd.2) =
      ((Matrix.SpecialLinearGroup.toLin' h) ((Matrix.SpecialLinearGroup.toLin' k) x.toAdd.1),
       (Matrix.SpecialLinearGroup.toLin' h) ((Matrix.SpecialLinearGroup.toLin' k) x.toAdd.2))
    rw [map_mul]
    rfl

abbrev Q := SemidirectProduct W H action

instance : Fintype Q :=
  Fintype.ofEquiv (W × H) SemidirectProduct.equivProd.symm

theorem translation_pow_two (w : W) : w ^ 2 = 1 := by
  rw [pow_two]
  change w.toAdd + w.toAdd = 0
  apply Prod.ext <;> funext i <;> exact add_self_eq_zero _

def good (q : Q) : Prop :=
  q.right = 1 ∧
    (q.left.toAdd.1 0) * (q.left.toAdd.2 1) -
      (q.left.toAdd.1 1) * (q.left.toAdd.2 0) ≠ 0

theorem good_pow_two (q : Q) (h : good q) : q ^ 2 = 1 := by
  have hq : q = SemidirectProduct.inl q.left := SemidirectProduct.ext rfl h.1
  rw [hq, ← map_pow, translation_pow_two, map_one]

abbrev Raw := F × F × F × F

def rawMatrix (r : Raw) : Matrix (Fin 2) (Fin 2) F :=
  !![r.1,r.2.1; r.2.2.1,r.2.2.2]

def rawDet (r : Raw) : F := r.1*r.2.2.2-r.2.1*r.2.2.1

def rawOne : Raw := (1,0,0,1)

def rawMul (x y : Raw) : Raw :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)

def rawPow (x : Raw) : ℕ → Raw
  | 0 => rawOne
  | n+1 => rawMul (rawPow x n) x

theorem rawMatrix_det (r : Raw) : (rawMatrix r).det = rawDet r := by
  rw [Matrix.det_fin_two]
  rfl

theorem rawMatrix_one : rawMatrix rawOne = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rawMatrix_mul (x y : Raw) : rawMatrix (rawMul x y) = rawMatrix x * rawMatrix y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix, rawMul, Matrix.mul_apply, Fin.sum_univ_two]

theorem rawMatrix_pow (x : Raw) (n : ℕ) : rawMatrix (rawPow x n) = rawMatrix x ^ n := by
  induction n with
  | zero => simpa [rawPow] using rawMatrix_one
  | succ n ih => rw [rawPow, rawMatrix_mul, ih, pow_succ]

theorem neg_eq_self (x : F) : -x = x :=
  (by decide : ∀ y : F, -y = y) x

theorem trace_cases (x : F) : x = 0 ∨ x = 1 ∨ x*x = x+1 :=
  (by decide : ∀ y : F, y = 0 ∨ y = 1 ∨ y*y = y+1) x

theorem matrix_add_self (M : Matrix (Fin 2) (Fin 2) F) : M+M = 0 := by
  apply Matrix.ext
  intro i j
  exact add_self_eq_zero (M i j)

theorem matrix_sq_trace (r : Raw) (hr : rawDet r = 1) :
    rawMatrix r ^ 2 = (r.1+r.2.2.2) • rawMatrix r + 1 := by
  rcases r with ⟨a,b,c,d⟩
  change a*d-b*c = 1 at hr
  rw [sub_eq_add_neg, neg_eq_self] at hr
  have hbc : b*c = a*d+1 := by
    calc b*c = (a*d+a*d)+b*c := by rw [add_self_eq_zero, zero_add]
      _ = a*d+(a*d+b*c) := add_assoc _ _ _
      _ = a*d+1 := by rw [hr]
  have hcb : c*b = a*d+1 := by rw [mul_comm c b, hbc]
  rw [pow_two, ← rawMatrix_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix, rawMul, hbc, hcb] <;> ring

private theorem pow_of_divides {M : Type*} [Monoid M] {x : M} {m n : ℕ}
    (hm : m ∣ n) (h : x ^ m = 1) : x ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one h).trans hm)

private theorem matrix_pow_thirty
    (M : Matrix (Fin 2) (Fin 2) F) (t : F)
    (h : M^2 = t • M + 1) : M^30 = 1 := by
  rcases trace_cases t with ht|ht|ht
  · have h2 : M^2=1 := by simpa [ht] using h
    exact pow_of_divides (by decide : 2 ∣ 30) h2
  · have h2 : M^2=M+1 := by simpa [ht] using h
    have h3 : M^3=1 := by
      calc M^3 = M^2*M := pow_succ M 2
        _ = (M+1)*M := congrArg (fun A => A * M) h2
        _ = M^2+M := by rw [add_mul, one_mul, ← pow_two]
        _ = 1 := by rw [h2, add_comm M (1 : Matrix (Fin 2) (Fin 2) F), add_assoc,
            matrix_add_self, add_zero]
    exact pow_of_divides (by decide : 3 ∣ 30) h3
  · have ht1 : t*t+1=t := by rw [ht, add_assoc, add_self_eq_zero, add_zero]
    have ht2 : t*t+t=1 := by
      rw [ht, add_comm t 1, add_assoc, add_self_eq_zero, add_zero]
    have h3 : M^3 = t • M + t • (1 : Matrix (Fin 2) (Fin 2) F) := by
      calc
        M^3 = M^2*M := pow_succ M 2
        _ = (t • M + 1) * M := congrArg (fun A => A * M) h
        _ = t • M^2 + M := by rw [add_mul, smul_mul_assoc, ← pow_two, one_mul]
        _ = (t*t) • M + t • (1 : Matrix (Fin 2) (Fin 2) F) + M := by rw [h, smul_add, smul_smul]
        _ = (t*t+1) • M + t • (1 : Matrix (Fin 2) (Fin 2) F) := by
          rw [add_smul, one_smul, add_right_comm ((t*t) • M) M (t • (1 : Matrix (Fin 2) (Fin 2) F))]
        _ = _ := by rw [ht1]
    have h4 : M^4 = M + t • (1 : Matrix (Fin 2) (Fin 2) F) := by
      calc
        M^4 = M^3*M := pow_succ M 3
        _ = t • M^2 + t • M := by rw [h3, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_two, one_mul]
        _ = (t*t+t) • M + t • (1 : Matrix (Fin 2) (Fin 2) F) := by
          rw [h, smul_add, smul_smul, add_right_comm, ← add_smul]
        _ = _ := by rw [ht2, one_smul]
    have h5 : M^5 = 1 := by
      calc
        M^5 = M^4*M := pow_succ M 4
        _ = M^2 + t • M := by rw [h4, add_mul, smul_mul_assoc, one_mul, ← pow_two]
        _ = 1 := by rw [h, add_comm (t • M) 1, add_assoc, matrix_add_self, add_zero]
    exact pow_of_divides (by decide : 5 ∣ 30) h5

theorem sl_pow_thirty (h : H) : h ^ 30 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) F := h
  let r : Raw := (M 0 0, M 0 1, M 1 0, M 1 1)
  have hm : rawMatrix r = M := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hr : rawDet r = 1 := by rw [← rawMatrix_det, hm]; exact h.property
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change M ^ 30 = 1
  exact matrix_pow_thirty M _ (by rw [← hm]; exact matrix_sq_trace r hr)

private theorem semidirect_power {N P : Type*} [Group N] [Group P]
    {φ : P →* MulAut N} (q : SemidirectProduct N P φ) (m n : ℕ)
    (hN : ∀ w : N, w ^ n = 1) (hP : q.right ^ m = 1) : q ^ (m*n) = 1 := by
  have hr : (q ^ m).right = 1 := by
    show SemidirectProduct.rightHom (φ := φ) (q ^ m) = 1
    rw [map_pow]
    exact hP
  have hi : q ^ m = SemidirectProduct.inl ((q ^ m).left) :=
    SemidirectProduct.ext rfl hr
  rw [pow_mul, hi, ← map_pow, hN, map_one]

theorem pow_sixty (q : Q) : q ^ 60 = 1 := by
  simpa only [Nat.reduceMul] using semidirect_power q 30 2 translation_pow_two
    (sl_pow_thirty q.right)

/-- The finite 2-by-2 matrix in certificate column encoding. -/
def matrix2 (a b c d : F) : Matrix (Fin 2) (Fin 2) F := !![a,b; c,d]

def omegaF : F := ⟨0,1⟩

def mark3 : H :=
  ⟨matrix2 0 1 1 1, by rw [Matrix.det_fin_two]; decide⟩

def mark5 : H :=
  ⟨matrix2 0 1 1 omegaF, by rw [Matrix.det_fin_two]; decide⟩

def transvection : H :=
  ⟨matrix2 1 1 0 1, by rw [Matrix.det_fin_two]; decide⟩

def lift3 : Q := SemidirectProduct.inr mark3
def lift5 : Q := SemidirectProduct.inr mark5
def lift4 : Q := ⟨Multiplicative.ofAdd (![0,1], ![0,0]), transvection⟩

theorem mark3_pow : mark3 ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change rawMatrix (0,1,1,1) ^ 3 = 1
  rw [← rawMatrix_pow, (by decide : rawPow (0,1,1,1) 3 = rawOne), rawMatrix_one]

theorem mark5_pow : mark5 ^ 5 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change rawMatrix (0,1,1,omegaF) ^ 5 = 1
  rw [← rawMatrix_pow, (by decide : rawPow (0,1,1,omegaF) 5 = rawOne), rawMatrix_one]

theorem lift3_order : orderOf lift3 = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [lift3, ← map_pow, mark3_pow, map_one]
  · intro h
    have hh := congrArg (fun q : Q => (q.right : Matrix (Fin 2) (Fin 2) F) 0 0) h
    exact (by decide : (0 : F) ≠ 1) hh

theorem lift5_order : orderOf lift5 = 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [lift5, ← map_pow, mark5_pow, map_one]
  · intro h
    have hh := congrArg (fun q : Q => (q.right : Matrix (Fin 2) (Fin 2) F) 0 0) h
    exact (by decide : (0 : F) ≠ 1) hh

theorem transvection_pow : transvection ^ 2 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change rawMatrix (1,1,0,1) ^ 2 = 1
  rw [← rawMatrix_pow, (by decide : rawPow (1,1,0,1) 2 = rawOne), rawMatrix_one]

theorem lift4_order : orderOf lift4 = 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have hv := congrArg (fun q : Q => q.left.toAdd.1 0) h
    exact (by decide : (lift4 ^ 2).left.toAdd.1 0 ≠ 0) hv
  · simpa only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using
      semidirect_power lift4 2 2 translation_pow_two transvection_pow

theorem exponent_eq_sixty : Monoid.exponent Q = 60 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one pow_sixty)
  have h3 : 3 ∣ Monoid.exponent Q := lift3_order ▸ Monoid.order_dvd_exponent lift3
  have h4 : 4 ∣ Monoid.exponent Q := lift4_order ▸ Monoid.order_dvd_exponent lift4
  have h5 : 5 ∣ Monoid.exponent Q := lift5_order ▸ Monoid.order_dvd_exponent lift5
  have h := Nat.lcm_dvd (Nat.lcm_dvd h3 h4) h5
  exact h

/-- An explicit entrywise presentation, useful for small closed checks
without reducing equality of matrix functions in the kernel. -/
def slRawEquiv : H ≃ {r : Raw // rawDet r = 1} where
  toFun h :=
    let M : Matrix (Fin 2) (Fin 2) F := h
    let r : Raw := (M 0 0, M 0 1, M 1 0, M 1 1)
    ⟨r, by
      have hm : rawMatrix r = M := by
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [← rawMatrix_det, hm]
      exact h.property⟩
  invFun r := ⟨rawMatrix r.val, (rawMatrix_det r.val).trans r.property⟩
  left_inv h := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv r := by apply Subtype.ext; rfl

theorem card_f4 : Fintype.card F = 4 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem card_sl : Fintype.card H = 60 := by
  rw [Fintype.card_congr slRawEquiv]
  decide

theorem card_crown : Fintype.card Q = 15360 := by
  rw [Fintype.card_congr (SemidirectProduct.equivProd : Q ≃ W × H),
    Fintype.card_prod, card_sl]
  have hw : Fintype.card W = 256 := by
    let e : W ≃ V × V :=
      ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_prod]
    have hv : Fintype.card V = 16 := by simp [card_f4]
    rw [hv]
  rw [hw]

/-- The full-rank translation denoted by x in the portable certificate. -/
def markX : Q := ⟨Multiplicative.ofAdd (![1,0], ![0,1]), 1⟩

theorem markX_good : good markX := ⟨rfl, by decide⟩

end Lucchini.CrownF4
