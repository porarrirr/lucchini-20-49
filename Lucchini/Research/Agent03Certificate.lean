import Mathlib.LinearAlgebra.Span.Basic

namespace Lucchini

/-- A functional that kills the supplied generators but not the target is
a certificate of nonmembership in their span, over any semiring. -/
theorem agent03_linear_nonmembership {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] R) (S : Set M) (t : M)
    (hS : ∀ x ∈ S, f x = 0) (ht : f t ≠ 0) :
    t ∉ Submodule.span R S := by
  intro h
  have hle : Submodule.span R S ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_ker.mpr (hS x hx)
  exact ht (LinearMap.mem_ker.mp (hle h))

/-- A finite linear combination of actual generators certifies membership. -/
theorem agent03_linear_membership {R M ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M]
    (S : Set M) (I : Finset ι) (a : ι → R) (v : ι → M)
    (hv : ∀ i ∈ I, v i ∈ S) (t : M)
    (ht : t = ∑ i ∈ I, a i • v i) : t ∈ Submodule.span R S := by
  classical
  rw [ht]
  exact (Submodule.span R S).sum_mem fun i hi =>
    (Submodule.span R S).smul_mem (a i) (Submodule.subset_span (hv i hi))

end Lucchini
