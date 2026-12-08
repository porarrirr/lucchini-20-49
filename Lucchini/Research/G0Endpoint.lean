module

public import Lucchini.Research.G0BadClasses
public import Lucchini.Research.G0FiberCentral
public import Lucchini.Research.G0NormalizerExec
public import Lucchini.Research.G0ShortRelations

@[expose] public section

namespace Lucchini.ActualG0Data

open CrownF4 (Q good lift3 lift5 markX)
open G0CertificateChecks G0CertificateEval G0CertificateWords
open G0BadClasses G0WreathCriterion

abbrev S := baseHom.range
abbrev G := extension S (lift 0) (lift 1) (lift 2)
abbrev π : G →* Q := projection S (lift 0) (lift 1) (lift 2)

def gLift (i : Fin 3) : G := ⟨lift i, Subgroup.mem_sup_right
  (Subgroup.subset_closure (by fin_cases i <;> simp))⟩

def gBase (k : K) : G := ⟨baseHom k, Subgroup.mem_sup_left ⟨k, rfl⟩⟩

def gBaseHom : K →* G where
  toFun := gBase
  map_one' := Subtype.ext (map_one baseHom)
  map_mul' a b := Subtype.ext (map_mul baseHom a b)

theorem eval_eq_short (w : Word) :
    evalWord w = G0ShortRelations.eval (lift 0) (lift 1) (lift 2) w := by
  unfold evalWord G0CertificateEval.eval G0ShortRelations.eval
  congr 1
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> fin_cases i <;> rfl

def gWord (w : Word) : G :=
  G0ShortRelations.eval (gLift 0) (gLift 1) (gLift 2) w

theorem gWord_val (w : Word) : (gWord w).val = evalWord w := by
  rw [eval_eq_short]
  exact G0ShortRelations.eval_map G.subtype (gLift 0) (gLift 1) (gLift 2) w

theorem projection_onto : Function.Surjective π :=
  projection_surjective S (lift 0) (lift 1) (lift 2) rfl rfl rfl

theorem ker_eq_range
    (hNorm : ∀ i : Fin 3, lift i ∈ Subgroup.normalizer (S : Set W))
    (hRel : ∀ w ∈ G0ShortRelations.relators, evalWord w ∈ S) :
    π.ker = gBaseHom.range := by
  have : (S.subgroupOf G).Normal := base_normal S (lift 0) (lift 1) (lift 2)
    (hNorm 0) (hNorm 1) (hNorm 2)
  have he := exact_kernel S (lift 0) (lift 1) (lift 2)
    (by rintro _ ⟨k, rfl⟩; rfl) projection_onto (gLift 0) (gLift 1) (gLift 2)
    rfl rfl rfl (G0ShortRelations.crownRelations_of_quotient_membership _
      (gLift 0) (gLift 1) (gLift 2) (by
        intro w hw
        change (gWord w).val ∈ S
        rw [gWord_val]
        exact hRel w hw))
  rw [he]
  ext g
  exact ⟨fun ⟨k,hk⟩ => ⟨k,Subtype.ext hk⟩, fun ⟨k,hk⟩ => ⟨k,congrArg Subtype.val hk⟩⟩

theorem refutation
    (hNorm : ∀ i : Fin 3, lift i ∈ Subgroup.normalizer (S : Set W))
    (hRel : ∀ w ∈ G0ShortRelations.relators, evalWord w ∈ S)
    (badWord : Fin 21 → Word)
    (hEnd : ∀ i, (evalWord (badWord i)).right = badReps i)
    (hFib : ∀ (i : Fin 21) (k : K), (baseHom k * evalWord (badWord i))^4 = 1) :
    ¬ Kourovka.«20.49».kourovka_20_49 := by
  apply refute_of_bad_fibers S (lift 0) (lift 1) (lift 2) rfl rfl rfl
    (CrownG0Packing.kernel_four B table_ok) lift_order_eight
  intro w hw hq hb
  rcases bad_reps_cover w.right hq hb with h | ⟨i,c,hc⟩
  · exact labelledWreath_pow_eq_one_of_right_one w h 4 (CrownG0Packing.kernel_four B table_ok)
  · obtain ⟨z,hz⟩ := projection_onto c
    let g : G := ⟨w,hw⟩
    let t := gWord (badWord i)
    have htc : π t = badReps i := by
      change t.val.right = _
      rw [gWord_val, hEnd]
    have hConj : π g = π z * π t * (π z)⁻¹ := by
      rw [hz, htc]
      exact hc
    have hFourth (k : K) : (gBaseHom k * t)^4 = 1 := by
      apply Subtype.ext
      change (baseHom k * t.val)^4 = 1
      rw [gWord_val]
      exact hFib i k
    have hh := G0BadLifts.fourth_of_conjugate_image π gBaseHom
      (le_of_eq (ker_eq_range hNorm hRel)) hConj hFourth
    exact congrArg Subtype.val hh

end Lucchini.ActualG0Data
