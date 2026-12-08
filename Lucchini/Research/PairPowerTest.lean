import Mathlib.GroupTheory.Exponent

namespace Lucchini

/-- If a multiplicative defect is multiplicative in its first variable, a
test on individual generators and ordered generator pairs controls every
positive word. In a finite group every element of a generated subgroup has
such an expression. The class-two power map is one application. -/
theorem pair_test_list {K A : Type*} [Monoid K] [Monoid A]
    (f : K → A) (B : K → K → A) (S : Set K)
    (h₁ : f 1 = 1)
    (hf : ∀ x y, f (x * y) = f x * f y * B x y)
    (hb₁ : ∀ y, B 1 y = 1)
    (hb : ∀ x y z, B (x * y) z = B x z * B y z)
    (hs : ∀ x ∈ S, f x = 1)
    (hp : ∀ x ∈ S, ∀ y ∈ S, f (x * y) = 1) :
    ∀ l : List K, (∀ x ∈ l, x ∈ S) → f l.prod = 1 := by
  have bp : ∀ x ∈ S, ∀ y ∈ S, B x y = 1 := by
    intro x hx y hy
    simpa [hf, hs x hx, hs y hy] using hp x hx y hy
  have hl : ∀ l : List K, (∀ x ∈ l, x ∈ S) →
      ∀ y ∈ S, B l.prod y = 1 := by
    intro l
    induction l with
    | nil => simpa using fun (_ : ∀ x ∈ ([] : List K), x ∈ S) y (_ : y ∈ S) => hb₁ y
    | cons x l ih =>
        intro hm y hy
        rw [List.prod_cons, hb, bp x (hm x (by simp)) y hy,
          ih (fun z hz => hm z (by simp [hz])) y hy, mul_one]
  -- Reverse induction puts the single generator in the second argument.
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [h₁]
  | append_singleton l x ih =>
      intro hm
      have hsx : x ∈ S := hm x (by simp)
      have hsl : ∀ y ∈ l, y ∈ S := fun y hy => hm y (by simp [hy])
      rw [List.prod_append, List.prod_singleton, hf, ih hsl,
        hs x hsx, hl l hsl x hsx, mul_one, mul_one]

end Lucchini
