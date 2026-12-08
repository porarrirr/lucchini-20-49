import Mathlib

/-! Independent algebraic certificate rules for the crown computations.
These rules do not assert the correctness or completeness of any crown row set.
Lean verification: not run. -/

namespace Lucchini.Research.IndependentCertificate

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A certificate lists original rows, with their coefficients. -/
def evalTerms (terms : List (R × V)) : V :=
  terms.foldr (fun p v => p.1 • p.2 + v) 0

theorem evalTerms_mem_span (rows : Set V) (terms : List (R × V))
    (h : ∀ p ∈ terms, p.2 ∈ rows) :
    evalTerms terms ∈ Submodule.span R rows := by
  induction terms with
  | nil =>
    simpa [evalTerms] using (Submodule.span R rows).zero_mem
  | cons p ps ih =>
    have hp : p.2 ∈ rows := h p (by simp)
    have hs : ∀ q ∈ ps, q.2 ∈ rows := by
      intro q hq
      exact h q (by simp [hq])
    change p.1 • p.2 + evalTerms ps ∈ Submodule.span R rows
    exact (Submodule.span R rows).add_mem
      ((Submodule.span R rows).smul_mem p.1 (Submodule.subset_span hp))
      (ih hs)

/-- The same certificate rule works over fields and over ZMod 4. -/
theorem member_of_certificate (rows : Set V) (t : V)
    (terms : List (R × V)) (h : ∀ p ∈ terms, p.2 ∈ rows)
    (ht : evalTerms terms = t) : t ∈ Submodule.span R rows := by
  rw [← ht]
  exact evalTerms_mem_span rows terms h

/-- A single separating linear map suffices, without field assumptions. -/
theorem nonmember_of_certificate (rows : Set V) (t : V)
    (f : V →ₗ[R] R) (h : ∀ v ∈ rows, f v = 0) (ht : f t ≠ 0) :
    t ∉ Submodule.span R rows := by
  intro hm
  have hle : Submodule.span R rows ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro v hv
    exact LinearMap.mem_ker.mpr (h v hv)
  exact ht (LinearMap.mem_ker.mp (hle hm))

end Lucchini.Research.IndependentCertificate
