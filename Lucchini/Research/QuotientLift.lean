import Lucchini.Research.Exponent

namespace Lucchini

/-- Candidate helper for bounding the exponent of a lifted pair by its containing subgroup. -/
theorem exponent_closure_dvd_of_mem {G : Type} [Group G]
    (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    Monoid.exponent (Subgroup.closure ({a, b} : Set G)) ∣ Monoid.exponent H := by
  have h : Subgroup.closure ({a, b} : Set G) ≤ H := by
    apply Subgroup.closure_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  exact Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion h) (by
    intro x y hxy
    apply Subtype.ext
    exact congrArg Subtype.val hxy)

end Lucchini
