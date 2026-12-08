import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Lucchini.RawLogCertificate

/-- Algebraic step in the lift from a binary bilinear central extension
to the integral doubled logarithm modulo four. -/
theorem lift_product (z z' z'' q q' q'' cross rev : ZMod 4)
    (hz : 2 * z'' = 2 * z + 2 * z' + 2 * cross)
    (hq : q'' = q + q' + cross + rev) :
    2 * z'' - q'' = (2 * z - q) + (2 * z' - q') + cross - rev := by
  rw [hz, hq]
  ring

theorem even_quadratic_zero (x : ZMod 4) : 4 * x = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  rw [h, zero_mul]

/-- Any additive certificate annihilating the original rows separates
the target from their integer span. No elimination assumptions. -/
theorem not_mem_of_separator {M : Type*} [AddCommGroup M]
    (S : Set M) (t : M) (chi : M →+ ZMod 4)
    (hs : ∀ s ∈ S, chi s = 0) (ht : chi t ≠ 0) :
    t ∉ AddSubgroup.closure S := by
  have hker : S ⊆ chi.ker := by
    intro s hs'
    change chi s = 0
    exact hs s hs'
  have hc : AddSubgroup.closure S ≤ chi.ker :=
    AddSubgroup.closure_le.mpr hker
  intro h
  have hzero := hc h
  change chi t = 0 at hzero
  exact ht hzero

/-- The positive replay requires every (possibly signed and scaled)
summand to be in the actual relation subgroup. -/
theorem sum_mem_of_entries {M : Type*} [AddCommGroup M]
    (H : AddSubgroup M) (xs : List M) (h : ∀ x ∈ xs, x ∈ H) :
    xs.sum ∈ H := by
  induction xs with
  | nil =>
    exact H.zero_mem
  | cons x xs ih =>
    have hx : x ∈ H := h x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ H := by
      intro y hy
      exact h y (by simp [hy])
    exact H.add_mem hx (ih hxs)

end Lucchini.RawLogCertificate
