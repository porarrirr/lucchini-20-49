import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Exponent

namespace Lucchini

variable {Q K : Type*} [Group Q] [Group K]

/-- Translation of label functions, with the convention that words advance
their base point by right multiplication. -/
def rightTranslateLabels (q : Q) : MulAut (Q → K) where
  toFun f v := f (v * q)
  invFun f v := f (v * q⁻¹)
  left_inv f := by funext v; simp [mul_assoc]
  right_inv f := by funext v; simp [mul_assoc]
  map_mul' _ _ := rfl

def rightTranslateLabelsHom : Q →* MulAut (Q → K) where
  toFun := rightTranslateLabels
  map_one' := by ext f v; simp [rightTranslateLabels]
  map_mul' q r := by ext f v; simp [rightTranslateLabels, mul_assoc]

abbrev LabelledWreath (Q K : Type*) [Group Q] [Group K] :=
  SemidirectProduct (Q → K) Q rightTranslateLabelsHom

instance labelledWreathFinite [Finite Q] [Finite K] :
    Finite (LabelledWreath Q K) :=
  Finite.of_injective (fun x => (x.left, x.right)) (fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem labelledWreath_mul_left (a b : LabelledWreath Q K) (v : Q) :
    (a * b).left v = a.left v * b.left (v * a.right) := rfl

theorem labelledWreath_pow_left (a : LabelledWreath Q K) (v : Q) (n : ℕ) :
    (a ^ (n + 1)).left v = a.left v * (a ^ n).left (v * a.right) := by
  rw [pow_succ', labelledWreath_mul_left]

theorem labelledWreath_pow_eq_one_of_right_one (a : LabelledWreath Q K)
    (ha : a.right = 1) (m : ℕ) (hK : ∀ k : K, k ^ m = 1) :
    a ^ m = 1 := by
  have h : a = SemidirectProduct.inl a.left :=
    SemidirectProduct.ext rfl ha
  rw [h, ← map_pow]
  have hp : a.left ^ m = 1 := by
    funext v
    exact hK (a.left v)
  rw [hp, map_one]

theorem labelledWreath_inv_left (a : LabelledWreath Q K) (v : Q) :
    a⁻¹.left v = (a.left (v * a.right⁻¹))⁻¹ := rfl

def labelledExtension {I : Type*} (g : I → Q) (labels : I → Q → K) :
    Subgroup (LabelledWreath Q K) :=
  Subgroup.closure (Set.range fun i => ⟨labels i, g i⟩)

theorem labelledExtension_map_right {I : Type*} (g : I → Q) (labels : I → Q → K) :
    (labelledExtension g labels).map SemidirectProduct.rightHom =
      Subgroup.closure (Set.range g) := by
  rw [labelledExtension, MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  ext q
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨labels i, g i⟩, ⟨i, rfl⟩, rfl⟩

def labelledProjection {I : Type*} (g : I → Q) (l : I → Q → K) :
    labelledExtension g l →* Q :=
  SemidirectProduct.rightHom.comp (labelledExtension g l).subtype

theorem labelledProjection_surjective {I : Type*} (g : I → Q) (l : I → Q → K)
    (h : Subgroup.closure (Set.range g) = ⊤) :
    Function.Surjective (labelledProjection g l) := by
  intro q
  have hq : q ∈ (labelledExtension g l).map SemidirectProduct.rightHom := by
    rw [labelledExtension_map_right, h]
    exact Subgroup.mem_top q
  obtain ⟨a, ha, rfl⟩ := hq
  exact ⟨⟨a, ha⟩, rfl⟩

theorem labelledProjection_ker_pow {I : Type*} (g : I → Q) (l : I → Q → K)
    (m : ℕ) (hK : ∀ k : K, k ^ m = 1)
    (a : labelledExtension g l) (ha : labelledProjection g l a = 1) :
    a ^ m = 1 :=
  Subtype.ext (labelledWreath_pow_eq_one_of_right_one a.val ha m hK)

end Lucchini
