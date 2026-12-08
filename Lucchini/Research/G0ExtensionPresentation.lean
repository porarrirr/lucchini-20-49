module

public import Lucchini.Research.G0Normalizer

@[expose] public section

namespace Lucchini.G0ExtensionPresentation

variable {W Q : Type*} [Group W] [Group Q]

def candidate (S : Subgroup W) (a b x : W) : Subgroup W :=
  Subgroup.closure ((S : Set W) ∪ {a,b,x})

theorem base_le_candidate (S : Subgroup W) (a b x : W) : S ≤ candidate S a b x :=
  fun _ hx => Subgroup.subset_closure (Or.inl hx)

theorem base_normal_in_candidate (S : Subgroup W) (a b x : W)
    (ha : a ∈ Subgroup.normalizer (S : Set W))
    (hb : b ∈ Subgroup.normalizer (S : Set W))
    (hx : x ∈ Subgroup.normalizer (S : Set W)) :
    (S.subgroupOf (candidate S a b x)).Normal := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer (base_le_candidate S a b x)).mpr
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases hg with hs|hm
  · exact Subgroup.le_normalizer hs
  · rcases hm with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hx

theorem candidate_quotient_generated (S : Subgroup W) (a b x : W)
    (ha : a ∈ Subgroup.normalizer (S : Set W))
    (hb : b ∈ Subgroup.normalizer (S : Set W))
    (hx : x ∈ Subgroup.normalizer (S : Set W)) :
    let H := candidate S a b x
    letI := base_normal_in_candidate S a b x ha hb hx
    let p := QuotientGroup.mk' (S.subgroupOf H)
    Subgroup.closure ({p ⟨a, Subgroup.subset_closure (by simp)⟩,
      p ⟨b, Subgroup.subset_closure (by simp)⟩,
      p ⟨x, Subgroup.subset_closure (by simp)⟩} : Set (H ⧸ S.subgroupOf H)) = ⊤ := by
  dsimp only
  let H := candidate S a b x
  let hN := base_normal_in_candidate S a b x ha hb hx
  let p := QuotientGroup.mk' (S.subgroupOf H)
  let ga : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let gb : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  let gx : H := ⟨x, Subgroup.subset_closure (by simp)⟩
  let L := Subgroup.closure ({p ga,p gb,p gx} : Set (H ⧸ S.subgroupOf H))
  change L = ⊤
  have hK : H ≤ (L.comap p).map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    rcases hw with hs|hw
    · let w' : H := ⟨w, base_le_candidate S a b x hs⟩
      refine ⟨w', ?_, rfl⟩
      change p w' ∈ L
      have h1 : p w' = 1 := (QuotientGroup.eq_one_iff w').mpr hs
      rw [h1]
      exact L.one_mem
    · rcases hw with rfl|rfl|rfl
      · exact ⟨ga,Subgroup.subset_closure (by simp),rfl⟩
      · exact ⟨gb,Subgroup.subset_closure (by simp),rfl⟩
      · exact ⟨gx,Subgroup.subset_closure (by simp),rfl⟩
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S.subgroupOf H) y
  obtain ⟨v,hv,he⟩ := hK g.property
  have heq : v = g := Subtype.ext he
  exact heq ▸ hv

/-- The forms of the short-presentation relations at the group level.
Checking a relation means that its value belongs to the proposed kernel. -/
structure ShortRelations (N : Subgroup W) (a b x : W) (tr : Fin 8 → W) : Prop where
  first : x = tr 0
  squares : ∀ i, tr i * tr i ∈ N
  commuting : Pairwise fun i j => (tr i)⁻¹*(tr j)⁻¹*tr i*tr j ∈ N
  conjA : ∀ i, ∃ y ∈ Subgroup.closure (Set.range tr), a*tr i*a⁻¹*y⁻¹ ∈ N
  conjB : ∀ i, ∃ y ∈ Subgroup.closure (Set.range tr), b*tr i*b⁻¹*y⁻¹ ∈ N
  triA : a^3 ∈ N
  triB : b^5 ∈ N
  triAB : (a*b⁻¹)^2 ∈ N

theorem card_quotient_le_of_short_relations [Finite W]
    (N : Subgroup W) [N.Normal] (a b x : W) (tr : Fin 8 → W)
    (hrel : ShortRelations N a b x tr)
    (hgen : Subgroup.closure
      ({QuotientGroup.mk' N a, QuotientGroup.mk' N b, QuotientGroup.mk' N x}
       : Set (W ⧸ N)) = ⊤) :
    Nat.card (W ⧸ N) ≤ 15360 := by
  let p := QuotientGroup.mk' N
  let u := p ∘ tr
  let T := Subgroup.closure (Set.range u)
  have hx : p x ∈ T := by
    rw [hrel.first]
    exact Subgroup.subset_closure ⟨0,rfl⟩
  have hs (i : Fin 8) : u i * u i = 1 := by
    change p (tr i) * p (tr i) = 1
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (hrel.squares i)
  have hc : Pairwise fun i j => Commute (u i) (u j) := by
    intro i j hij
    have he := (QuotientGroup.eq_one_iff _).mpr (hrel.commuting hij)
    change p ((tr i)⁻¹*(tr j)⁻¹*tr i*tr j) = 1 at he
    have h' : (p (tr j)*p (tr i))⁻¹ * (p (tr i)*p (tr j)) = 1 := by
      rw [← map_mul, ← map_inv, ← map_mul, mul_inv_rev, ← map_mul]
      simpa only [mul_assoc] using he
    exact (inv_mul_eq_one.mp h').symm
  have hsub : Subgroup.closure (Set.range tr) ≤ T.comap p := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure ⟨i,rfl⟩
  have hconj (g : W) (i : Fin 8)
      (hs : ∃ y ∈ Subgroup.closure (Set.range tr), g*tr i*g⁻¹*y⁻¹ ∈ N) :
      (MulAut.conj (p g)) (u i) ∈ T := by
    obtain ⟨y,hy,he⟩ := hs
    have he' := (QuotientGroup.eq_one_iff _).mpr he
    change p (g*tr i*g⁻¹*y⁻¹) = 1 at he'
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at he'
    change p g * p (tr i) * (p g)⁻¹ ∈ T
    rw [he']
    exact hsub hy
  have h1 : (p a)^3 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hrel.triA
  have h2 : (p b)^5 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hrel.triB
  have h3 : (p a*(p b)⁻¹)^2 = 1 := by
    rw [← map_inv, ← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hrel.triAB
  exact CrownShortPresentation.card_le_of_three_generators (p a) (p b) (p x) u hgen hx hs hc
    (fun i => hconj a i (hrel.conjA i)) (fun i => hconj b i (hrel.conjB i))
    (by rw [h1]; exact T.one_mem) (by rw [h2]; exact T.one_mem) (by rw [h3]; exact T.one_mem)

theorem kernel_of_short_relations [Finite W] [Finite Q]
    (p : W →* Q) (hp : Function.Surjective p) (hQ : Nat.card Q = 15360)
    (N : Subgroup W) [N.Normal] (hN : N ≤ p.ker) (a b x : W) (tr : Fin 8 → W)
    (hrel : ShortRelations N a b x tr)
    (hgen : Subgroup.closure
      ({QuotientGroup.mk' N a, QuotientGroup.mk' N b, QuotientGroup.mk' N x}
       : Set (W ⧸ N)) = ⊤) : p.ker = N :=
  CrownShortPresentation.ker_eq_of_surjective_relative_bound p hp N hN
    (by rw [hQ]; exact card_quotient_le_of_short_relations N a b x tr hrel hgen)

/-- The eight concrete conjugators used by the 48-relator certificate. -/
def conjugators (a b : W) : Fin 8 → W := ![1,a,b,b⁻¹,a*b,a*b⁻¹,b^2,a*b^2]

def translationWords (a b x : W) (i : Fin 8) : W :=
  (MulAut.conj (conjugators a b i)) x

/-- The eight involution relations require only the single checked
relation `x²`, since the eight translation words are conjugates. -/
theorem short_relations_from_checked_words
    (N : Subgroup W) [hN : N.Normal] (a b x : W)
    (hx : x^2 ∈ N)
    (hc : Pairwise fun i j => (translationWords a b x i)⁻¹*(translationWords a b x j)⁻¹*
      translationWords a b x i*translationWords a b x j ∈ N)
    (hA : ∀ i, ∃ y ∈ Subgroup.closure (Set.range (translationWords a b x)),
      a*translationWords a b x i*a⁻¹*y⁻¹ ∈ N)
    (hB : ∀ i, ∃ y ∈ Subgroup.closure (Set.range (translationWords a b x)),
      b*translationWords a b x i*b⁻¹*y⁻¹ ∈ N)
    (ha : a^3 ∈ N) (hb : b^5 ∈ N) (hab : (a*b⁻¹)^2 ∈ N) :
    ShortRelations N a b x (translationWords a b x) where
  first := by simp [translationWords,conjugators]
  squares i := by
    change (MulAut.conj (conjugators a b i)) x *
      (MulAut.conj (conjugators a b i)) x ∈ N
    rw [← map_mul, ← pow_two]
    exact hN.conj_mem _ hx _
  commuting := hc
  conjA := hA
  conjB := hB
  triA := ha
  triB := hb
  triAB := hab

end Lucchini.G0ExtensionPresentation
