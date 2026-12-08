/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.GroupTheory.Exponent

@[expose] public section

namespace Kourovka.«20.49»

/-- The proposition of Formal Conjectures' theorem of the same name, available before it is proved. -/
def kourovka_20_49 : Prop :=
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G

end Kourovka.«20.49»
