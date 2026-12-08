module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Algebra.Field.ZMod
public import Lucchini.Research.Triangle235
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace Lucchini.CrownShortPresentation

variable {G Q : Type*} [Group G] [Group Q]

abbrev BitGroup := Multiplicative (ZMod 2)

theorem bitGroup_cases (a : BitGroup) : a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) :=
  (by decide : ∀ a : BitGroup, a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2)) a

/-- An involution is the image of the binary generator. -/
def bitLift (x : G) (hx : x*x = 1) : BitGroup →* G where
  toFun a := if a = 1 then 1 else x
  map_one' := by simp
  map_mul' a b := by
    have ha : (Multiplicative.ofAdd (1 : ZMod 2) : BitGroup) ≠ 1 := by decide
    have hb : (Multiplicative.ofAdd (1 : ZMod 2) : BitGroup) *
        Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
    rcases bitGroup_cases a with rfl|rfl <;>
      rcases bitGroup_cases b with rfl|rfl <;> simp [ha,hb,hx]

/-- A commuting family of involutions gives a section from the binary
coordinate product. In applications these are the images of the basis
words modulo the squared, commutator and correction relators. -/
def bitSection {I : Type*} [Fintype I] (basis : I → G)
    (hsq : ∀ i, basis i * basis i = 1)
    (hcomm : Pairwise fun i j => Commute (basis i) (basis j)) :
    (I → BitGroup) →* G :=
  MonoidHom.noncommPiCoprod (fun i => bitLift (basis i) (hsq i)) (by
    intro i j hij x y
    change Commute (if x = 1 then 1 else basis i) (if y = 1 then 1 else basis j)
    split <;> split
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact hcomm hij)

theorem bitSection_basis {I : Type*} [Fintype I] [DecidableEq I] (basis : I → G)
    (hsq : ∀ i, basis i * basis i = 1)
    (hcomm : Pairwise fun i j => Commute (basis i) (basis j)) (i : I) :
    bitSection basis hsq hcomm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) = basis i := by
  have ha : (Multiplicative.ofAdd (1 : ZMod 2) : BitGroup) ≠ 1 := by decide
  simp [bitSection, bitLift,ha]

/-- The product of eight commuting involutions has at most 256
distinct binary normal forms. -/
theorem eight_involutions_bound (b : Fin 8 → G)
    (hsq : ∀ i, b i*b i = 1)
    (hc : Pairwise fun i j => Commute (b i) (b j)) :
    Nat.card (Subgroup.closure (Set.range b)) ≤ 256 := by
  let f := bitSection b hsq hc
  have hle : Subgroup.closure (Set.range b) ≤ f.range := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)), bitSection_basis b hsq hc i⟩
  let _ : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact (Subgroup.card_le_of_le hle).trans
    ((Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_pi]; decide))

/-- The order bound after the eight translations are shown to generate a
normal subgroup of size at most 256. The triangle quotient is proved by
the checked rewriting certificate, not assumed to be A5. -/
theorem card_le_of_translation_quotient (T : Subgroup G) [T.Normal]
    (hT : Nat.card T ≤ 256) (a b x : G)
    (gen : Subgroup.closure ({a,b,x} : Set G) = ⊤)
    (hx : x ∈ T) (ha : a^3 ∈ T) (hb : b^5 ∈ T) (hab : (a*b⁻¹)^2 ∈ T) :
    Nat.card G ≤ 15360 := by
  let p := QuotientGroup.mk' T
  let H := Subgroup.closure ({p a, (p b)⁻¹} : Set (G ⧸ T))
  have hmem_a : p a ∈ H := Subgroup.subset_closure (by simp)
  have hmem_b : p b ∈ H := by
    have hi : (p b)⁻¹ ∈ H := Subgroup.subset_closure (by simp)
    simpa using H.inv_mem hi
  have hmem_x : p x ∈ H := by
    have h : p x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [h]
    exact H.one_mem
  have hmap : Subgroup.closure ({a,b,x} : Set G) ≤ H.comap p := by
    apply (Subgroup.closure_le _).2
    intro g hg
    rcases hg with rfl|rfl|rfl
    · exact hmem_a
    · exact hmem_b
    · exact hmem_x
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective T
  have htop : H = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨g,rfl⟩ := hp y
    exact hmap (by rw [gen]; exact Subgroup.mem_top g)
  have h1 : (p a)^3 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ha
  have h2' : (p b)^5 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hb
  have h2 : ((p b)⁻¹)^5 = 1 := by rw [inv_pow,h2',inv_one]
  have h3 : (p a*(p b)⁻¹)^2 = 1 := by
    rw [← map_inv, ← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hab
  have h60 := Triangle235.card_closure_le_sixty _ _ h1 h2 h3
  change Nat.card H ≤ 60 at h60
  rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv] at h60
  rw [← T.card_mul_index, T.index_eq_card]
  exact (Nat.mul_le_mul hT h60).trans (by decide)

/-- For a finite subgroup, one-sided preservation by conjugation is
enough to normalize it: the restricted conjugation map is injective. -/
theorem mem_normalizer_of_conj_mem (T : Subgroup G) [Finite T] (g : G)
    (h : ∀ x ∈ T, (MulAut.conj g) x ∈ T) : g ∈ Subgroup.normalizer (T : Set G) := by
  let f (x : T) : T := ⟨(MulAut.conj g) x, h x x.property⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact (MulAut.conj g).injective (congrArg Subtype.val hxy)
  have hs : Function.Surjective f := Finite.surjective_of_injective hinj
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · intro x hx
    obtain ⟨y, hy⟩ := hs ⟨x,hx⟩
    exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

/-- Abstract size proof for the short crown presentation. The sixteen
conjugation rules are used only through membership in the subgroup
generated by the eight translation words. -/
theorem card_le_of_three_generators [Finite G] (a b x : G) (tr : Fin 8 → G)
    (gen : Subgroup.closure ({a,b,x} : Set G) = ⊤)
    (hx : x ∈ Subgroup.closure (Set.range tr))
    (squares : ∀ i, tr i*tr i = 1)
    (commuting : Pairwise fun i j => Commute (tr i) (tr j))
    (conjugates_a : ∀ i, (MulAut.conj a) (tr i) ∈ Subgroup.closure (Set.range tr))
    (conjugates_b : ∀ i, (MulAut.conj b) (tr i) ∈ Subgroup.closure (Set.range tr))
    (ha : a^3 ∈ Subgroup.closure (Set.range tr))
    (hb : b^5 ∈ Subgroup.closure (Set.range tr))
    (hab : (a*b⁻¹)^2 ∈ Subgroup.closure (Set.range tr)) :
    Nat.card G ≤ 15360 := by
  let T := Subgroup.closure (Set.range tr)
  have hm (g : G) (hg : ∀ i, (MulAut.conj g) (tr i) ∈ T) :
      g ∈ Subgroup.normalizer (T : Set G) := by
    apply mem_normalizer_of_conj_mem T g
    have hc : T ≤ T.comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨i,rfl⟩
      exact hg i
    exact fun y hy => hc hy
  have htop : Subgroup.normalizer (T : Set G) = ⊤ := by
    have hin : Subgroup.closure ({a,b,x} : Set G) ≤ Subgroup.normalizer (T : Set G) := by
      apply (Subgroup.closure_le _).2
      intro g hg
      rcases hg with rfl|rfl|rfl
      · exact hm _ conjugates_a
      · exact hm _ conjugates_b
      · exact Subgroup.le_normalizer hx
    rw [gen] at hin
    exact top_unique hin
  let hN : T.Normal := Subgroup.normalizer_eq_top_iff.mp htop
  exact card_le_of_translation_quotient T (eight_involutions_bound tr squares commuting)
    a b x gen hx ha hb hab

theorem ker_eq_of_surjective_relative_bound [Finite G] [Finite Q]
    (p : G →* Q) (hp : Function.Surjective p) (S : Subgroup G) [S.Normal]
    (hS : S ≤ p.ker) (hcard : Nat.card (G ⧸ S) ≤ Nat.card Q) :
    p.ker = S := by
  classical
  let f := QuotientGroup.lift S p hS
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := hp q
    exact ⟨QuotientGroup.mk' S g, QuotientGroup.lift_mk' S hS g⟩
  let := Fintype.ofFinite (G ⧸ S)
  let := Fintype.ofFinite Q
  have hcardEq := Nat.le_antisymm hcard (Nat.card_le_card_of_surjective f hs)
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hs, by simpa only [Nat.card_eq_fintype_card] using hcardEq⟩).1
  apply le_antisymm _ hS
  intro g hg
  apply (QuotientGroup.eq_one_iff g).mp
  apply hinj
  rw [map_one]
  exact hg

end Lucchini.CrownShortPresentation
