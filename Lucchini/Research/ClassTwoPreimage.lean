import Mathlib

namespace Lucchini

/-- Abstract fiber invariance for a power map with a multiplicative defect.
The application to a class-two group uses its commutator power in the
second variable. This lemma deliberately leaves the collection identity
and construction of that homomorphism as explicit hypotheses. -/
theorem power_fiber_invariant_of_defect
    {P C : Type*} [Group P] [Group C]
    (K : Subgroup P) (S : Set P) (f : P → C) (b : P → P →* C)
    (hgen : Subgroup.closure S = ⊤)
    (hprod : ∀ u v : P, f (u * v) = f u * f v * b u v)
    (hK : ∀ k ∈ K, f k = 1)
    (hS : ∀ s ∈ S, f s = 1)
    (hKS : ∀ k ∈ K, ∀ s ∈ S, f (k * s) = 1)
    (k : P) (hk : k ∈ K) (x : P) :
    f (k * x) = f x := by
  have hsub : S ⊆ (b k).ker := by
    intro s hs
    change b k s = 1
    simpa only [hprod k s, hK k hk, hS s hs, one_mul] using hKS k hk s hs
  have hle : Subgroup.closure S ≤ (b k).ker :=
    (Subgroup.closure_le (b k).ker).mpr hsub
  have hx : x ∈ Subgroup.closure S := by
    rw [hgen]
    exact Subgroup.mem_top x
  have hb : b k x = 1 := hle hx
  simp only [hprod k x, hK k hk, hb, one_mul, mul_one]

end Lucchini
