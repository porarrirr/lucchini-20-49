import Lucchini.Target

namespace Lucchini

/-- Collect a power into the conjugates of its first factor and a power
of its second factor. For elementary abelian kernels the product is the norm. -/
theorem mul_pow_eq_conjugate_prod_mul_pow {G : Type*} [Group G] (u x : G) (n : ℕ) :
    (u * x) ^ n =
      ((List.range n).map (fun i => x ^ i * u * (x ^ i)⁻¹)).prod * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (u * x), ih, List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [pow_succ x]
    simp only [mul_assoc, inv_mul_cancel_left]

end Lucchini
