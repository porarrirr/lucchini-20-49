module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Lucchini.Target

@[expose] public section

/-!
# Abstract selective-crown refutation of Kourovka 20.49

If a finite group `G` admits a homomorphism `π : G →* Q` to a finite quotient `Q`
with exponent-dividing-4 kernel, exponent `120` (witnessed by elements projecting to
orders `3`, `5` and a lift of order `8`), such that every element with `(g ^ 15) ^ 4 ≠ 1`
has `good (π (g ^ 15))`, and no 2-generated subgroup of `Q` simultaneously contains
elements of orders `3`, `5` and a `good` element, then `¬ Kourovka.«20.49».kourovka_20_49`.
-/

namespace Lucchini.Research

private lemma exists_pow_dvd_of_prime_pow_dvd_exponent {H : Type} [Group H] [Finite H]
    {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) (hdvd : p ^ k ∣ Monoid.exponent H) :
    ∃ x : H, p ^ k ∣ orderOf x := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hlcm : Monoid.exponent H = Finset.univ.lcm (fun x : H => orderOf x) := by
    apply Nat.dvd_antisymm
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
      rw [← orderOf_dvd_iff_pow_eq_one]
      exact Finset.dvd_lcm (Finset.mem_univ x)
    · refine Finset.lcm_dvd fun x _ => ?_
      exact Monoid.order_dvd_exponent x
  rw [hlcm] at hdvd
  have hmem : ∀ s : Finset H, p ^ k ∣ s.lcm (fun x : H => orderOf x) →
      ∃ x ∈ s, p ^ k ∣ orderOf x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.lcm_empty, Nat.dvd_one] at h
      have h1 : p ^ k ≠ 1 := by
        intro heq
        have := (Nat.pow_eq_one.mp heq).resolve_right (Nat.ne_of_gt hk)
        exact hp.ne_one this
      exact False.elim (h1 h)
    | insert a s _ ih =>
      intro h
      rw [Finset.lcm_insert] at h
      change p ^ k ∣ Nat.lcm (orderOf a) (s.lcm (fun x : H => orderOf x)) at h
      by_cases h1 : p ^ k ∣ orderOf a
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · have ha_pos : 0 < orderOf a := orderOf_pos a
        have hs_pos : 0 < s.lcm (fun x : H => orderOf x) := by
          by_contra h0
          have hzero : s.lcm (fun x : H => orderOf x) = 0 := by omega
          rw [Finset.lcm_eq_zero_iff] at hzero
          rcases hzero with ⟨y, _, hy⟩
          exact (orderOf_pos y).ne' hy
        have h2 : p ^ k ∣ s.lcm (fun x : H => orderOf x) := by
          rw [Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.lcm_ne_zero ha_pos.ne' hs_pos.ne')] at h
          rw [Nat.factorization_lcm ha_pos.ne' hs_pos.ne', Finsupp.sup_apply] at h
          rw [Nat.Prime.pow_dvd_iff_le_factorization hp ha_pos.ne'] at h1
          rw [Nat.Prime.pow_dvd_iff_le_factorization hp hs_pos.ne']
          omega
        rcases ih h2 with ⟨x, hx, hxdvd⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, hxdvd⟩
  rcases hmem Finset.univ hdvd with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma exists_orderOf_eq_prime_of_dvd_exponent {H : Type} [Group H] [Finite H]
    {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Monoid.exponent H) :
    ∃ x : H, orderOf x = p := by
  have hdvd' : p ^ 1 ∣ Monoid.exponent H := by simpa using hdvd
  rcases exists_pow_dvd_of_prime_pow_dvd_exponent hp (by omega) hdvd' with ⟨x, hx⟩
  simp only [pow_one] at hx
  rcases hx with ⟨k, hk⟩
  have hpos : 0 < orderOf x := orderOf_pos x
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  refine ⟨x ^ k, ?_⟩
  rw [orderOf_pow' x hk_ne, hk, Nat.gcd_eq_right (dvd_mul_left k p),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk_ne)]

/-- If a finite group `G` surjects onto `Q` with exponent-dividing-4 kernel, has exponent `120`
with every element satisfying `(g ^ 15) ^ 4 ≠ 1` projecting via `g ^ 15` to a `good` element
of `Q`, and no 2-generated subgroup of `Q` simultaneously contains an element of order `3`,
an element of order `5`, and a `good` element, then Kourovka Problem 20.49 is false. -/
theorem not_kourovka_20_49_of_selective_extension
    {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (π : G →* Q)
    (good : Q → Prop)
    (h_exp120 : ∀ g : G, g ^ 120 = 1)
    (h_ord8 : ∃ g : G, g ^ 4 ≠ 1 ∧ g ^ 8 = 1)
    (h_ord3 : ∃ g : G, (π g) ^ 3 = 1 ∧ π g ≠ 1)
    (h_ord5 : ∃ g : G, (π g) ^ 5 = 1 ∧ π g ≠ 1)
    (h_ker : ∀ k : G, π k = 1 → k ^ 4 = 1)
    (h_sel : ∀ g : G, (g ^ 15) ^ 4 ≠ 1 → good (π (g ^ 15)))
    (h_obstr : ∀ a b : Q,
      (∃ x ∈ Subgroup.closure ({a, b} : Set Q), x ^ 3 = 1 ∧ x ≠ 1) →
      (∃ y ∈ Subgroup.closure ({a, b} : Set Q), y ^ 5 = 1 ∧ y ≠ 1) →
      (∃ z ∈ Subgroup.closure ({a, b} : Set Q), good z) → False) :
    ¬ Kourovka.«20.49».kourovka_20_49 := by
  intro h2049
  have hexp_dvd : Monoid.exponent G ∣ 120 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one h_exp120
  have h8_dvd : 8 ∣ Monoid.exponent G := by
    rcases h_ord8 with ⟨g, hg4, hg8⟩
    have ho : orderOf g = 8 := by
      have hd : orderOf g ∣ 2 ^ 3 := by simpa using orderOf_dvd_of_pow_eq_one hg8
      have hnd : ¬ (orderOf g ∣ 2 ^ 2) := fun h => hg4 (orderOf_dvd_iff_pow_eq_one.mp (by simpa using h))
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd with ⟨k, hk_le, hk_eq⟩
      rw [hk_eq] at hnd ⊢
      have hk3 : k = 3 := by
        by_contra hne
        have hk2 : k ≤ 2 := by omega
        exact hnd (Nat.pow_dvd_pow 2 hk2)
      rw [hk3]; rfl
    rw [← ho]
    exact Monoid.order_dvd_exponent g
  have h3_dvd : 3 ∣ Monoid.exponent G := by
    rcases h_ord3 with ⟨g, hg3, hg1⟩
    have hpi : orderOf (π g) = 3 := by
      have hd : orderOf (π g) ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
      have hne1 : orderOf (π g) ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hd).resolve_left hne1
    have hd1 : 3 ∣ orderOf g := by
      rw [← hpi]
      exact orderOf_map_dvd π g
    exact dvd_trans hd1 (Monoid.order_dvd_exponent g)
  have h5_dvd : 5 ∣ Monoid.exponent G := by
    rcases h_ord5 with ⟨g, hg5, hg1⟩
    have hpi : orderOf (π g) = 5 := by
      have hd : orderOf (π g) ∣ 5 := orderOf_dvd_of_pow_eq_one hg5
      have hne1 : orderOf (π g) ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hd).resolve_left hne1
    have hd1 : 5 ∣ orderOf g := by
      rw [← hpi]
      exact orderOf_map_dvd π g
    exact dvd_trans hd1 (Monoid.order_dvd_exponent g)
  have h120_dvd : 120 ∣ Monoid.exponent G := by
    have h24 : 24 ∣ Monoid.exponent G :=
      (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_dvd h3_dvd
    exact (by decide : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd h24 h5_dvd
  have hexpG : Monoid.exponent G = 120 := Nat.dvd_antisymm hexp_dvd h120_dvd
  rcases h2049 G inferInstance inferInstance with ⟨a, b, hab⟩
  set H := Subgroup.closure ({a, b} : Set G)
  have hexpH : Monoid.exponent H = 120 := hab.trans hexpG
  have hmap : ∀ x : H, π (x : G) ∈ Subgroup.closure ({π a, π b} : Set Q) := by
    intro ⟨x, hx⟩
    have hx' : π x ∈ Subgroup.map π H := ⟨x, hx, rfl⟩
    rw [MonoidHom.map_closure, Set.image_pair] at hx'
    exact hx'
  have h3H : ∃ x ∈ Subgroup.closure ({π a, π b} : Set Q), x ^ 3 = 1 ∧ x ≠ 1 := by
    rcases exists_orderOf_eq_prime_of_dvd_exponent (by decide : Nat.Prime 3)
      (by rw [hexpH]; decide : 3 ∣ Monoid.exponent H) with ⟨x, hx3⟩
    refine ⟨π (x : G), hmap x, ?_, ?_⟩
    · rw [← map_pow, show (x : G) ^ 3 = 1 from by
        have : x ^ 3 = 1 := by rw [← hx3]; exact pow_orderOf_eq_one x
        exact congrArg Subtype.val this, map_one]
    · intro hpi1
      have h4 : (x : G) ^ 4 = 1 := h_ker x hpi1
      have h4H : x ^ 4 = 1 := Subtype.ext h4
      have hd : 3 ∣ 4 := by rw [← hx3]; exact orderOf_dvd_of_pow_eq_one h4H
      omega
  have h5H : ∃ y ∈ Subgroup.closure ({π a, π b} : Set Q), y ^ 5 = 1 ∧ y ≠ 1 := by
    rcases exists_orderOf_eq_prime_of_dvd_exponent (by decide : Nat.Prime 5)
      (by rw [hexpH]; decide : 5 ∣ Monoid.exponent H) with ⟨y, hy5⟩
    refine ⟨π (y : G), hmap y, ?_, ?_⟩
    · rw [← map_pow, show (y : G) ^ 5 = 1 from by
        have : y ^ 5 = 1 := by rw [← hy5]; exact pow_orderOf_eq_one y
        exact congrArg Subtype.val this, map_one]
    · intro hpi1
      have h4 : (y : G) ^ 4 = 1 := h_ker y hpi1
      have h4H : y ^ 4 = 1 := Subtype.ext h4
      have hd : 5 ∣ 4 := by rw [← hy5]; exact orderOf_dvd_of_pow_eq_one h4H
      omega
  have hgoodH : ∃ z ∈ Subgroup.closure ({π a, π b} : Set Q), good z := by
    rcases exists_pow_dvd_of_prime_pow_dvd_exponent (p := 2) (k := 3)
      (by decide : Nat.Prime 2) (by omega)
      (by rw [hexpH]; decide : 2 ^ 3 ∣ Monoid.exponent H) with ⟨z, hz8⟩
    have h60 : ((z : G) ^ 15) ^ 4 ≠ 1 := by
      intro h0
      have h0' : (z : G) ^ 60 = 1 := by simpa [← pow_mul] using h0
      have h0H : z ^ 60 = 1 := Subtype.ext h0'
      have hd : orderOf z ∣ 60 := orderOf_dvd_of_pow_eq_one h0H
      have h8_60 : 8 ∣ 60 := dvd_trans hz8 hd
      omega
    refine ⟨π ((z : G) ^ 15), ?_, h_sel (z : G) h60⟩
    rw [map_pow]
    exact Subgroup.pow_mem _ (hmap z) 15
  exact h_obstr (π a) (π b) h3H h5H hgoodH

end Lucchini.Research
