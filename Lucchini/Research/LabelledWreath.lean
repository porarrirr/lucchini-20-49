module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Exponent

@[expose] public section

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

theorem labelledWreath_four_at_root (a : LabelledWreath Q K)
    (hbase : a.right ^ 2 = 1) (hroot : a.left 1 = 1) :
    (a ^ 4).left 1 = (a.left a.right) ^ 2 := by
  have hr : (a ^ 2).right = 1 := by
    change SemidirectProduct.rightHom (a ^ 2) = 1
    rw [map_pow]
    exact hbase
  have hl : (a ^ 2).left 1 = a.left a.right := by
    rw [pow_two, labelledWreath_mul_left, hroot, one_mul, one_mul]
  rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, pow_two, labelledWreath_mul_left, hr,
    mul_one, hl, ← pow_two]

def labelledMark {I : Type*} (g : I → Q) (l : I → Q → K) (i : I) :
    labelledExtension g l :=
  ⟨⟨l i, g i⟩, Subgroup.subset_closure ⟨i,rfl⟩⟩

/-- Only the labels on the first two edges of the marked orbit are needed
to verify an order-eight witness. The entire certificate is needed for
the forbidden-power hypotheses, but not for this positive witness. -/
theorem labelledMark_order_eight {I : Type*} (g : I → Q) (l : I → Q → K) (i : I)
    (hbase : g i ^ 2 = 1) (hroot : l i 1 = 1)
    (hlabel : l i (g i) ^ 2 ≠ 1) (hK : ∀ k : K, k ^ 4 = 1) :
    orderOf (labelledMark g l i) = 8 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let a := labelledMark g l i
  have hπ : labelledProjection g l (a ^ 2) = 1 := by
    rw [map_pow]
    exact hbase
  have h8 : (a ^ 2) ^ 4 = 1 := labelledProjection_ker_pow g l 4 hK _ hπ
  change orderOf a = 8
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · intro h
    have h' := congrArg (fun b : labelledExtension g l => b.val.left 1) h
    change ((a.val ^ 4).left 1) = 1 at h'
    exact hlabel ((labelledWreath_four_at_root a.val hbase hroot).symm.trans h')
  · simpa only [← pow_mul, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] using h8

end Lucchini
