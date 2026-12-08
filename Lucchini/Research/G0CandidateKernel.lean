import Lucchini.Research.G0ShortWordBridge

namespace Lucchini.G0CandidateKernel

open G0ShortWordBridge G0ExtensionPresentation G0FixedDirection WreathLeftCoordinate

variable {K : Type*} [Group K]

abbrev W := LabelledWreath CrownF4.Q K

abbrev Ext (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K)) :=
  candidate (embedBase F).range (L 1) (L 2) (L 0)

def liftIn (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K))
    (i : Fin 3) : Ext F L :=
  ⟨L i, Subgroup.subset_closure (Or.inr (by fin_cases i <;> simp))⟩

def project (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K)) :
    Ext F L →* CrownF4.Q :=
  SemidirectProduct.rightHom.comp (Ext F L).subtype

theorem project_surjective (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K))
    (hL : ∀ i, (L i).right = CrownF4.marks i) :
    Function.Surjective (project F L) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← CrownF4.marks_generate]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨liftIn F L i,hL i⟩

theorem kernel_eq_range [Finite K] (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K))
    (hL : ∀ i, (L i).right = CrownF4.marks i)
    (hN : ∀ i, L i ∈ Subgroup.normalizer ((embedBase F).range : Set _))
    (wa wb : Fin 8 → List (Fin 8)) (hW : CheckedWords (embedBase F).range L wa wb) :
    (project F L).ker = (embedBase F).range.subgroupOf (Ext F L) := by
  let S := (embedBase F).range
  let G := Ext F L
  let hNorm : (S.subgroupOf G).Normal :=
    base_normal_in_candidate S (L 1) (L 2) (L 0) (hN 1) (hN 2) (hN 0)
  have hwords : CheckedWords (S.subgroupOf G) (liftIn F L) wa wb :=
    transfer_words G.subtype S (liftIn F L) L rfl wa wb hW
  have hbase : S.subgroupOf G ≤ (project F L).ker := by
    rintro y ⟨z,hz⟩
    show y.val.right = 1
    change (embedBase F) z = y.val at hz
    rw [← hz]
    rfl
  have hcard : Nat.card CrownF4.Q = 15360 := by
    rw [Nat.card_eq_fintype_card]
    exact CrownF4.card_crown
  exact kernel_of_short_relations (project F L) (project_surjective F L hL) hcard
    (S.subgroupOf G) hbase (liftIn F L 1) (liftIn F L 2) (liftIn F L 0)
    _ (short_of_checked_words _ _ wa wb hwords)
    (candidate_quotient_generated S (L 1) (L 2) (L 0) (hN 1) (hN 2) (hN 0))

theorem kernel_pow_four [Finite K] (F : CrownF4.Q → K →* K) (L : Fin 3 → W (K := K))
    (hL : ∀ i, (L i).right = CrownF4.marks i)
    (hN : ∀ i, L i ∈ Subgroup.normalizer ((embedBase F).range : Set _))
    (wa wb : Fin 8 → List (Fin 8)) (hW : CheckedWords (embedBase F).range L wa wb)
    (hK : ∀ k : K, k^4 = 1) (y : Ext F L) (hy : project F L y = 1) : y^4 = 1 := by
  have h : y ∈ (project F L).ker := hy
  rw [kernel_eq_range F L hL hN wa wb hW] at h
  obtain ⟨k,hk⟩ := h
  apply Subtype.ext
  change y.val^4 = 1
  change (embedBase F) k = y.val at hk
  rw [← hk, ← map_pow, hK k, map_one]

end Lucchini.G0CandidateKernel
