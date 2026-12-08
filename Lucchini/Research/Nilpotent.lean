import Lucchini.Research.Exponent
import Mathlib.GroupTheory.Nilpotent

namespace Lucchini

/-- If an element has order equal to the exponent of `G`, then `G` has a 2-generated
(in fact cyclic) subgroup with the same exponent. -/
theorem exists_two_generated_same_exponent_of_exists_orderOf_eq
    {G : Type} [Group G] (h : ∃ a : G, orderOf a = Monoid.exponent G) :
    ∃ a b : G, Monoid.exponent (Subgroup.closure ({a, b} : Set G)) = Monoid.exponent G := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, a, ?_⟩
  apply Nat.dvd_antisymm (exponent_subgroup_dvd _)
  have hmem : a ∈ Subgroup.closure ({a, a} : Set G) := Subgroup.subset_closure (by simp)
  have hord : orderOf (⟨a, hmem⟩ : Subgroup.closure ({a, a} : Set G)) = Monoid.exponent G := by
    rw [Subgroup.orderOf_mk, ha]
  rw [← hord]
  exact Monoid.order_dvd_exponent _

/-- Every finite `p`-group contains an element whose order equals the exponent of the group. -/
theorem exists_orderOf_eq_exponent_of_isPGroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p G) :
    ∃ a : G, orderOf a = Monoid.exponent G := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := G)
  refine ⟨a, ha.trans ?_⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hdvd : Monoid.exponent G ∣ p ^ k := hk ▸ Group.exponent_dvd_nat_card
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [hm, hp.factorization_pow, Finsupp.single_eq_same]

/-- Every finite nilpotent group contains an element whose order equals its exponent. -/
theorem exists_orderOf_eq_exponent_of_isNilpotent
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ a : G, orderOf a = Monoid.exponent G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let e := Sylow.directProductOfNormal (G := G) (fun {p hp P} => inferInstance)
  let T := ∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (↑P : Subgroup G)
  have hcoord : ∀ (p : (Nat.card G).primeFactors) (P : Sylow p G),
      ∃ x : (↑P : Subgroup G), orderOf x = Monoid.exponent (↑P : Subgroup G) := by
    intro p P
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact exists_orderOf_eq_exponent_of_isPGroup P.isPGroup
  choose x hx using hcoord
  have hord : orderOf x = Monoid.exponent T := by
    apply Nat.dvd_antisymm (Monoid.order_dvd_exponent x)
    rw [Monoid.exponent_pi]
    apply Finset.lcm_dvd
    intro p _
    rw [Monoid.exponent_pi]
    apply Finset.lcm_dvd
    intro P _
    rw [← hx p P]
    let f : T →* (↑P : Subgroup G) :=
      (Pi.evalMonoidHom (fun P : Sylow p G => (↑P : Subgroup G)) P).comp
        (Pi.evalMonoidHom (fun q : (Nat.card G).primeFactors =>
          ∀ Q : Sylow q G, (↑Q : Subgroup G)) p)
    exact orderOf_map_dvd f x
  refine ⟨e x, ?_⟩
  calc
    orderOf (e x) = orderOf x := orderOf_injective e.toMonoidHom e.injective x
    _ = Monoid.exponent T := hord
    _ = Monoid.exponent G := Monoid.exponent_eq_of_mulEquiv e

/-- Every finite nilpotent group has a 2-generated (in fact cyclic) subgroup with the same
exponent. -/
theorem exists_two_generated_same_exponent_of_isNilpotent
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ a b : G, Monoid.exponent (Subgroup.closure ({a, b} : Set G)) = Monoid.exponent G :=
  exists_two_generated_same_exponent_of_exists_orderOf_eq exists_orderOf_eq_exponent_of_isNilpotent

end Lucchini
