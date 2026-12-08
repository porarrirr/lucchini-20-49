import Lucchini.Target

namespace Lucchini

/-- A pair contained in a subgroup cannot generate a subgroup with larger exponent. -/
theorem exponent_closure_pair_dvd_of_mem {G : Type} [Group G]
    (K : Subgroup G) {a b : G} (ha : a ∈ K) (hb : b ∈ K) :
    Monoid.exponent (Subgroup.closure {a, b}) ∣ Monoid.exponent K := by
  have hle : Subgroup.closure ({a, b} : Set G) ≤ K := by
    apply Subgroup.closure_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  refine Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion hle) ?_
  intro x y h
  exact Subtype.ext (congrArg Subtype.val h)

/-- If both fibers lie in an exponent-deficient subgroup, no lifts of this pair work.
This obstruction does not require the pair to generate the whole quotient. -/
theorem no_exponent_preserving_lift_of_bounded_fibers {G Q : Type} [Group G] [Group Q]
    (f : G →* Q) (K : Subgroup G) (a b : Q)
    (ha : ∀ x : G, f x = a → x ∈ K)
    (hb : ∀ y : G, f y = b → y ∈ K)
    (hK : ¬ Monoid.exponent G ∣ Monoid.exponent K) :
    ¬ ∃ x y : G, f x = a ∧ f y = b ∧
      Monoid.exponent (Subgroup.closure {x, y}) = Monoid.exponent G := by
  rintro ⟨x, y, hx, hy, hxy⟩
  apply hK
  rw [← hxy]
  exact exponent_closure_pair_dvd_of_mem K (ha x hx) (hb y hy)

end Lucchini
