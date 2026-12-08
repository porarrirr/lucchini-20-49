import Lucchini.Research.MinimalExponent
import Mathlib.Data.Nat.Factorization.PrimePow

namespace Lucchini

/-- A group is coprimely invariably generated if it has a finite set of elements of
pairwise coprime orders such that every choice of conjugates generates the whole group. -/
def IsCoprimelyInvariablyGenerated (G : Type*) [Group G] : Prop :=
  ∃ S : Finset G,
    (S : Set G).Pairwise (fun x y => Nat.Coprime (orderOf x) (orderOf y)) ∧
    ∀ c : G → G,
      Subgroup.closure ((fun g => c g * g * (c g)⁻¹) '' (S : Set G)) = ⊤

/-- Every finite minimal-exponent group is coprimely invariably generated
(Detomi–Lucchini–Roney-Dougal, 2014). -/
theorem isMinimalExponent_imp_coprimelyInvariablyGenerated
    {G : Type} [Group G] [Finite G] (hMin : IsMinimalExponent G) :
    IsCoprimelyInvariablyGenerated G := by
  classical
  let e := Monoid.exponent G
  have he0 : e ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hex : ∀ p ∈ e.primeFactors, ∃ g : G, orderOf g = p ^ e.factorization p := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).exists_orderOf_eq_pow_factorization_exponent (G := G)
  choose g hg using hex
  let S : Finset G := e.primeFactors.attach.image (fun p => g p.1 p.2)
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    have hpq : p ≠ q := by
      intro heq
      subst heq
      exact hxy rfl
    rw [hg p hp, hg q hq]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hpp hqq).mpr hpq).pow _ _
  · intro c
    let H : Subgroup G :=
      Subgroup.closure ((fun x => c x * x * (c x)⁻¹) '' (S : Set G))
    apply hMin H
    apply Nat.dvd_antisymm (exponent_subgroup_dvd H)
    have hH0 : Monoid.exponent H ≠ 0 := Monoid.exponent_ne_zero_of_finite
    rw [← Nat.factorization_le_iff_dvd he0 hH0]
    intro p
    by_cases hp : p ∈ e.primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [← hpp.pow_dvd_iff_le_factorization hH0]
      have hmemS : g p hp ∈ S := by
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨p, hp, rfl⟩
      have hmemH : c (g p hp) * g p hp * (c (g p hp))⁻¹ ∈ H := by
        apply Subgroup.subset_closure
        exact ⟨g p hp, hmemS, rfl⟩
      have hconj : orderOf (c (g p hp) * g p hp * (c (g p hp))⁻¹) = orderOf (g p hp) := by
        have h1 := orderOf_injective (MulAut.conj (c (g p hp))).toMonoidHom
          (MulAut.conj (c (g p hp))).injective (g p hp)
        simpa [MulAut.conj_apply] using h1
      have hord : orderOf (⟨c (g p hp) * g p hp * (c (g p hp))⁻¹, hmemH⟩ : H) =
          p ^ e.factorization p := by
        rw [Subgroup.orderOf_mk, hconj, hg p hp]
      rw [← hord]
      exact Monoid.order_dvd_exponent _
    · have hzero : e.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.support_factorization e ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hzero]

/-- Coprime invariable generation is preserved under surjective group homomorphisms. -/
theorem coprimelyInvariablyGenerated_of_surjective
    {G K : Type*} [Group G] [Group K] (f : G →* K) (hf : Function.Surjective f)
    (hG : IsCoprimelyInvariablyGenerated G) :
    IsCoprimelyInvariablyGenerated K := by
  classical
  obtain ⟨S, hcop, hgen⟩ := hG
  refine ⟨S.image f, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (congrArg f h)
    exact (hcop hx hy hxy).coprime_dvd_left (orderOf_map_dvd f x)
      |>.coprime_dvd_right (orderOf_map_dvd f y)
  · intro cK
    choose s hs using hf
    let cG : G → G := fun g => s (cK (f g))
    have htop := hgen cG
    have hmap : (Subgroup.closure
        ((fun g => cG g * g * (cG g)⁻¹) '' (S : Set G))).map f =
        Subgroup.closure ((fun k => cK k * k * (cK k)⁻¹) '' ((S.image f : Finset K) : Set K)) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext k
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨f g, ⟨g, hg, rfl⟩, ?_⟩
        simp [cG, hs]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨cG g * g * (cG g)⁻¹, ⟨g, hg, rfl⟩, ?_⟩
        simp [cG, hs]
    rw [← hmap, htop, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (fun k => ⟨s k, hs k⟩)]

end Lucchini
