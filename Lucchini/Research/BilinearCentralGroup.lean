module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Lucchini

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- A central extension whose cocycle is bilinear. The group law is
multiplicative in Lean, with additive coordinate groups. -/
@[ext]
structure BilinearCentralGroup (B : A →+ A →+ C) where
  base : A
  center : C

variable {B : A →+ A →+ C}

instance : Mul (BilinearCentralGroup B) where
  mul a b := ⟨a.base + b.base, a.center + b.center + B a.base b.base⟩

instance : One (BilinearCentralGroup B) where
  one := ⟨0, 0⟩

instance : Inv (BilinearCentralGroup B) where
  inv a := ⟨-a.base, -a.center + B a.base a.base⟩

@[simp] theorem bilinearCentral_mul_base (a b : BilinearCentralGroup B) :
    (a*b).base = a.base+b.base := rfl

@[simp] theorem bilinearCentral_mul_center (a b : BilinearCentralGroup B) :
    (a*b).center = a.center+b.center+B a.base b.base := rfl

@[simp] theorem bilinearCentral_one_base : (1 : BilinearCentralGroup B).base = 0 := rfl
@[simp] theorem bilinearCentral_one_center : (1 : BilinearCentralGroup B).center = 0 := rfl
@[simp] theorem bilinearCentral_inv_base (a : BilinearCentralGroup B) : a⁻¹.base = -a.base := rfl
@[simp] theorem bilinearCentral_inv_center (a : BilinearCentralGroup B) :
    a⁻¹.center = -a.center+B a.base a.base := rfl

instance : Group (BilinearCentralGroup B) where
  mul_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp only [bilinearCentral_mul_center, bilinearCentral_mul_base, map_add,
        AddMonoidHom.add_apply]
      abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp
    · simp only [bilinearCentral_mul_center, bilinearCentral_inv_center,
        bilinearCentral_inv_base, map_neg, AddMonoidHom.neg_apply, bilinearCentral_one_center]
      abel

instance [Finite A] [Finite C] : Finite (BilinearCentralGroup B) :=
  Finite.of_injective (fun x => (x.base, x.center)) (fun _ _ h =>
    BilinearCentralGroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem bilinearCentral_commute_of_base_zero (a b : BilinearCentralGroup B)
    (ha : a.base = 0) : Commute a b := by
  show a*b = b*a
  ext <;> simp [ha, add_comm]

theorem bilinearCentral_commutator_base_zero (a b : BilinearCentralGroup B) :
    (a * b * a⁻¹ * b⁻¹).base = 0 := by
  simp [add_assoc]

theorem bilinearCentral_pow_four (a : BilinearCentralGroup B)
    (hA : ∀ v : A, v + v = 0) (hC : ∀ c : C, c + c = 0) :
    a ^ 4 = 1 := by
  have hab : (a ^ 2).base = 0 := by rw [pow_two, bilinearCentral_mul_base, hA]
  have hpow : (a ^ 2) ^ 2 = 1 := by
    rw [pow_two]
    ext <;> simp [hab, hC]
  simpa only [← pow_mul, Nat.reduceMul] using hpow

end Lucchini
