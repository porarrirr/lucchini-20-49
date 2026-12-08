import Lucchini.Research.Exponent

namespace Lucchini

/-- A group has minimal exponent if no proper subgroup has the same exponent. -/
def IsMinimalExponent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Monoid.exponent H = Monoid.exponent G → H = ⊤

/-- Every finite group contains a minimal-exponent subgroup with the same exponent. -/
theorem exists_minimal_exponent_subgroup (G : Type*) [Group G] [Finite G] :
    ∃ H : Subgroup G, Monoid.exponent H = Monoid.exponent G ∧ IsMinimalExponent H := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ H : Subgroup G, Nat.card H = n ∧ Monoid.exponent H = Monoid.exponent G
  have hP : ∃ n, P n := ⟨Nat.card (⊤ : Subgroup G), ⊤, rfl, Subgroup.exponent_top⟩
  obtain ⟨H, hHcard, hHexp⟩ := Nat.find_spec hP
  refine ⟨H, hHexp, ?_⟩
  intro K hKexp
  by_contra hKtop
  let K' : Subgroup G := K.map H.subtype
  have hK'equiv : K ≃* K' :=
    Subgroup.equivMapOfInjective K H.subtype Subtype.val_injective
  have hK'exp : Monoid.exponent K' = Monoid.exponent G := by
    rw [← Monoid.exponent_eq_of_mulEquiv hK'equiv, hKexp, hHexp]
  have hK'card_eq : Nat.card K' = Nat.card K :=
    Nat.card_congr hK'equiv.symm.toEquiv
  have hKlt : Nat.card K < Nat.card H := by
    have : Fintype H := Fintype.ofFinite H
    have : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective K.subtype Subtype.val_injective ?_
    intro hsurj
    apply hKtop
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := hsurj x
    exact hy ▸ y.2
  have hlt : Nat.card K' < Nat.find hP := by
    rw [hK'card_eq, ← hHcard]
    exact hKlt
  exact Nat.find_min hP hlt ⟨K', rfl, hK'exp⟩

/-- Kourovka 20.49 holds if and only if every finite minimal-exponent group is 2-generated. -/
theorem kourovka_20_49_iff_minimal_exponent_two_generated :
    Kourovka.«20.49».kourovka_20_49 ↔
      ∀ (G : Type) (_ : Group G), Finite G → IsMinimalExponent G →
        ∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤ := by
  constructor
  · intro hK G _ hFin hMin
    obtain ⟨a, b, hab⟩ := hK G ‹Group G› hFin
    exact ⟨a, b, hMin _ hab⟩
  · intro hMin G _ hFin
    have : Finite G := hFin
    obtain ⟨H, hHexp, hHmin⟩ := exists_minimal_exponent_subgroup G
    obtain ⟨a, b, hab⟩ := hMin H inferInstance inferInstance hHmin
    refine ⟨a.1, b.1, ?_⟩
    have hmap : (Subgroup.closure ({a, b} : Set H)).map H.subtype =
        Subgroup.closure ({a.1, b.1} : Set G) := by
      rw [MonoidHom.map_closure]
      simp
    have htop : (⊤ : Subgroup H).map H.subtype = H := by
      ext x
      simp
    have hcl : Subgroup.closure ({a.1, b.1} : Set G) = H := by
      rw [← hmap, hab, htop]
    rw [hcl, hHexp]

end Lucchini
