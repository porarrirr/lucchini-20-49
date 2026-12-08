import Lucchini.Target

namespace Lucchini

/-- A quotient keeps the order of a prime-power element exactly when it does not
kill its highest nonidentity power. The homomorphism need not be surjective. -/
theorem orderOf_map_eq_prime_pow_succ_iff
    {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G)
    {p a : ℕ} (hp : p.Prime) (hx : orderOf x = p ^ (a + 1)) :
    orderOf (f x) = p ^ (a + 1) ↔ f (x ^ p ^ a) ≠ 1 := by
  rw [map_pow, ne_eq, ← orderOf_dvd_iff_pow_eq_one]
  have hdiv : orderOf (f x) ∣ p ^ (a + 1) := by
    rw [← hx]
    exact orderOf_map_dvd f x
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  constructor
  · intro h hd
    rw [h] at hd
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd
    exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a))) hle
  · intro hn
    by_contra hne
    have hka : k ≤ a := by
      have hkn : k ≠ a + 1 := fun heq => hne (he.trans (congrArg (p ^ ·) heq))
      omega
    apply hn
    rw [he]
    exact pow_dvd_pow p hka

/-- If two homomorphisms have disjoint kernels, either projection losing the
top prime power forces the other projection to keep it. -/
theorem orderOf_map_eq_prime_pow_succ_of_disjoint_kernels
    {G H J : Type*} [Group G] [Group H] [Group J]
    (f : G →* H) (g : G →* J) (x : G)
    {p a : ℕ} (hp : p.Prime) (hx : orderOf x = p ^ (a + 1))
    (hsep : f.ker ⊓ g.ker = ⊥) (hf : f (x ^ p ^ a) = 1) :
    orderOf (g x) = p ^ (a + 1) := by
  apply (orderOf_map_eq_prime_pow_succ_iff g x hp hx).mpr
  intro hg
  have hm : x ^ p ^ a ∈ f.ker ⊓ g.ker := ⟨hf, hg⟩
  rw [hsep] at hm
  have hpow : x ^ p ^ a = 1 := hm
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [hx] at hd
  have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a))) hle

end Lucchini
