module

public import Lucchini.Research.CayleyKernelGenerators
public import Lucchini.Research.CrownF4Generation
public import Lucchini.Research.CrownF4SmallIndex
public import Lucchini.Research.CrownShortPresentation
public import Lucchini.Research.LabelledWreath

@[expose] public section

namespace Lucchini.G0WreathCriterion

open CrownF4

abbrev Wreath (K : Type) [Group K] := LabelledWreath Q K

variable {K : Type} [Group K]

/-- The extension includes the certified base subgroup along with the three lifts. -/
def extension (S : Subgroup (Wreath K)) (a b x : Wreath K) :
    Subgroup (Wreath K) :=
  S ⊔ Subgroup.closure ({a, b, x} : Set (Wreath K))

def projection (S : Subgroup (Wreath K)) (a b x : Wreath K) : extension S a b x →* Q :=
  SemidirectProduct.rightHom.comp (extension S a b x).subtype

theorem base_normal (S : Subgroup (Wreath K)) (a b x : Wreath K)
    (ha : a ∈ Subgroup.normalizer (S : Set (Wreath K)))
    (hb : b ∈ Subgroup.normalizer (S : Set (Wreath K)))
    (hx : x ∈ Subgroup.normalizer (S : Set (Wreath K))) :
    (S.subgroupOf (extension S a b x)).Normal := by
  let T := extension S a b x
  have hT : T ≤ Subgroup.normalizer (S : Set (Wreath K)) := by
    apply sup_le Subgroup.le_normalizer
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hx
  constructor
  intro n hn g
  exact (Subgroup.mem_normalizer_iff.mp (hT g.property) n).mp hn

theorem projection_surjective (S : Subgroup (Wreath K)) (a b x : Wreath K)
    (ha : a.right = lift3) (hb : b.right = lift5) (hx : x.right = markX) :
    Function.Surjective (projection S a b x) := by
  let T := extension S a b x
  let p := projection S a b x
  have hm : ∀ w ∈ ({a, b, x} : Set (Wreath K)), w ∈ T :=
    fun _ hw => Subgroup.mem_sup_right (Subgroup.subset_closure hw)
  have htop : p.range = ⊤ := by
    apply top_unique
    rw [← certificate_marks_generate, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact ⟨⟨x, hm x (by simp)⟩, hx⟩
    · exact ⟨⟨a, hm a (by simp)⟩, ha⟩
    · exact ⟨⟨b, hm b (by simp)⟩, hb⟩
  exact MonoidHom.range_eq_top.mp htop

theorem quotient_marks_generate (S : Subgroup (Wreath K)) (a b x : Wreath K)
    [hN : (S.subgroupOf (extension S a b x)).Normal]
    (A B X : extension S a b x)
    (ha : A.val = a) (hb : B.val = b) (hx : X.val = x) :
    let J := S.subgroupOf (extension S a b x)
    let f := QuotientGroup.mk' J
    Subgroup.closure ({f A, f B, f X} : Set (extension S a b x ⧸ J)) = ⊤ := by
  intro J f
  let U := Subgroup.closure ({f A, f B, f X} : Set (extension S a b x ⧸ J))
  have hsub : ∀ t : extension S a b x, f t ∈ U := by
    let V := (U.comap f).map (extension S a b x).subtype
    have hSV : S ≤ V := by
      intro s hs
      let t : extension S a b x := ⟨s, Subgroup.mem_sup_left hs⟩
      exact ⟨t, by
        change f t ∈ U
        have ht : f t = 1 := (QuotientGroup.eq_one_iff t).2 hs
        rw [ht]
        exact U.one_mem, rfl⟩
    have hMV : Subgroup.closure ({a,b,x} : Set (Wreath K)) ≤ V := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨A, Subgroup.subset_closure (by simp), ha⟩
      · exact ⟨B, Subgroup.subset_closure (by simp), hb⟩
      · exact ⟨X, Subgroup.subset_closure (by simp), hx⟩
    intro t
    obtain ⟨s, hs, he⟩ := (sup_le hSV hMV : extension S a b x ≤ V) t.property
    have hst : s = t := Subtype.ext he
    exact hst ▸ hs
  apply top_unique
  intro q _
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J q
  exact hsub t


/-- Certificate interface for identifying the projection kernel. All the
relation checks take place in the quotient by the proposed base subgroup. -/
structure CrownRelations {T : Type} [Group T] (A B X : T) where
  translation : Fin 8 → T
  mark_mem : X ∈ Subgroup.closure (Set.range translation)
  involutions : ∀ i, translation i * translation i = 1
  commute : Pairwise fun i j => Commute (translation i) (translation j)
  conj_a : ∀ i, (MulAut.conj A) (translation i) ∈ Subgroup.closure (Set.range translation)
  conj_b : ∀ i, (MulAut.conj B) (translation i) ∈ Subgroup.closure (Set.range translation)
  pow_a : A ^ 3 = 1
  pow_b : B ^ 5 = 1
  pow_ab : (A * B⁻¹) ^ 2 = 1

theorem exact_kernel [Finite K] (S : Subgroup (Wreath K)) (a b x : Wreath K)
    [hN : (S.subgroupOf (extension S a b x)).Normal]
    (hS : ∀ s ∈ S, (s : Wreath K).right = 1)
    (hp : Function.Surjective (projection S a b x))
    (A B X : extension S a b x)
    (ha : A.val = a) (hb : B.val = b) (hx : X.val = x)
    (hRelations : let J := S.subgroupOf (extension S a b x)
      let f := QuotientGroup.mk' J
      CrownRelations (f A) (f B) (f X)) :
    (projection S a b x).ker = S.subgroupOf (extension S a b x) := by
  let J := S.subgroupOf (extension S a b x)
  let f := QuotientGroup.mk' J
  change CrownRelations (f A) (f B) (f X) at hRelations
  refine CrownShortPresentation.ker_eq_of_surjective_relative_bound _ hp J ?_ ?_
  · intro s hs
    exact hS s.val hs
  let C := Subgroup.closure (Set.range hRelations.translation)
  have hA : (f A)^3 ∈ C := by rw [hRelations.pow_a]; exact C.one_mem
  have hB : (f B)^5 ∈ C := by rw [hRelations.pow_b]; exact C.one_mem
  have hAB : (f A * (f B)⁻¹)^2 ∈ C := by rw [hRelations.pow_ab]; exact C.one_mem
  have hcard := CrownShortPresentation.card_le_of_three_generators
    (f A) (f B) (f X) hRelations.translation
    (quotient_marks_generate S a b x A B X ha hb hx)
    hRelations.mark_mem hRelations.involutions hRelations.commute
    hRelations.conj_a hRelations.conj_b
    hA hB hAB
  simpa only [Nat.card_eq_fintype_card, card_crown] using hcard

/-- The final implication once the finite array checks supply the bad fibers. -/
theorem refute_of_bad_fibers [Finite K] (S : Subgroup (Wreath K)) (a b x : Wreath K)
    (ha : a.right = lift3) (hb : b.right = lift5) (hx : x.right = markX)
    (hK : ∀ k : K, k ^ 4 = 1) (hX : orderOf x = 8)
    (hbad : ∀ w ∈ extension S a b x, w.right ^ 4 = 1 →
      ¬ good w.right → w ^ 4 = 1) : ¬ Kourovka.«20.49».kourovka_20_49 := by
  let X : extension S a b x := ⟨x, Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))⟩
  have horder : orderOf X = 8 := by
    rw [← orderOf_injective (extension S a b x).subtype Subtype.val_injective]
    exact hX
  exact notKourovka_of_checked_selective_crown (projection S a b x) good
    (projection_surjective S a b x ha hb hx) exponent_eq_sixty X horder good_pow_two
    (fun w hw => Subtype.ext (labelledWreath_pow_eq_one_of_right_one w.val hw 4 hK))
    (fun w hq hng => Subtype.ext (hbad w.val w.property hq hng))
    full_of_exponent_fifteen_and_good no_generating_pair

end Lucchini.G0WreathCriterion
