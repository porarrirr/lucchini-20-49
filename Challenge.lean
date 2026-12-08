module

public import Mathlib.GroupTheory.Exponent

public section

/--
The negative answer to Kourovka Notebook Problem 20.49, proposed by Andrea Lucchini.
There is a finite group in which no pair of elements generates a subgroup
with the same exponent as the whole group.
-/
theorem Lucchini.Palomar.refutation :
    ¬ (∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G) := by
  sorry
