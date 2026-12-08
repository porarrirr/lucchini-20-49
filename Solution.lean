module

public import Lucchini.Result

public section

/-- The exponent-120 counterexample gives the negative answer to Problem 20.49. -/
theorem Lucchini.Palomar.refutation :
    ¬ (∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G) :=
  Lucchini.Result.refutation
