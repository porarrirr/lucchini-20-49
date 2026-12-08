import Mathlib

namespace Lucchini.Research.Agent03

/-- A replayed word in the original relators belongs to their generated subgroup.
The factor membership hypotheses are deliberately explicit. -/
theorem list_prod_mem_closure {G : Type*} [Group G] (S : Set G)
    (xs : List G) (h : ∀ x ∈ xs, x ∈ Subgroup.closure S) :
    xs.prod ∈ Subgroup.closure S := by
  induction xs with
  | nil => simpa using (Subgroup.closure S).one_mem
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (Subgroup.closure S).mul_mem
      (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- A homomorphism killing every original relator kills their generated subgroup. -/
theorem not_mem_closure_of_separator {G H : Type*} [Group G] [Group H]
    (S : Set G) (t : G) (f : G →* H)
    (hS : ∀ s ∈ S, f s = 1) (ht : f t ≠ 1) :
    t ∉ Subgroup.closure S := by
  intro h
  apply ht
  have hk : Subgroup.closure S ≤ f.ker := by
    apply Subgroup.closure_le.mpr
    intro s hs
    exact hS s hs
  exact hk h

/-- A linear separator excludes membership in an additive relation span. -/
theorem not_mem_span_of_separator {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (S : Set M) (t : M) (f : M →ₗ[R] N)
    (hS : ∀ s ∈ S, f s = 0) (ht : f t ≠ 0) :
    t ∉ Submodule.span R S := by
  intro h
  apply ht
  have hk : Submodule.span R S ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro s hs
    exact hS s hs
  exact hk h

end Lucchini.Research.Agent03
