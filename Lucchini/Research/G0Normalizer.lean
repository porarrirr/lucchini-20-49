module

public import Lucchini.Research.G0FixedDirection
public import Lucchini.Research.CrownShortPresentation

@[expose] public section

namespace Lucchini.G0Normalizer

open WreathLeftCoordinate G0FixedDirection CrownG0Packing

variable {Q K : Type*} [Group Q] [Group K]

/-- Test conjugation of a base element using the left-array convention.
The orientation of the shift matters even when the quotient is finite. -/
theorem conjugation_matrix (g : Q) (s : Q → K) (f : Q → K →* K) (x y : K) :
    (MulAut.conj (ofLeft g s)) (embedBase f x) = embedBase f y ↔
      ∀ q, s q * f q x = f (g*q) y * s q := by
  change ofLeft g s * embedBase f x * (ofLeft g s)⁻¹ = embedBase f y ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  change ofLeft g s * ofLeft 1 (fun q => f q x) =
    ofLeft 1 (fun q => f q y) * ofLeft g s ↔ _
  rw [ofLeft_mul, ofLeft_mul]
  simp only [one_mul, mul_one]
  constructor
  · intro h q
    simpa only [toLeft_ofLeft] using congrArg (fun w : LabelledWreath Q K => toLeft w q) h
  · intro h
    exact congrArg (ofLeft g) (funext h)

/-- The numerical test need only give an image for the conjugate of each
generator. Finiteness turns one-sided preservation into normalization. -/
theorem mem_normalizer_of_basis [Finite K] (g : Q) (s : Q → K) (f : Q → K →* K)
    (S : Set K) (hgen : Subgroup.closure S = ⊤)
    (h : ∀ x ∈ S, ∃ y : K, ∀ q, s q * f q x = f (g*q) y * s q) :
    ofLeft g s ∈ Subgroup.normalizer ((embedBase f).range : Set (LabelledWreath Q K)) := by
  let E := embedBase f
  let T := E.range
  let C := (MulAut.conj (ofLeft g s)).toMonoidHom
  let _ : Finite T := Finite.of_surjective E.rangeRestrict E.rangeRestrict_surjective
  have hsub : Subgroup.closure S ≤ T.comap (C.comp E) := by
    apply (Subgroup.closure_le _).2
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y, ((conjugation_matrix g s f x y).mpr hy).symm⟩
  apply CrownShortPresentation.mem_normalizer_of_conj_mem T
  rintro _ ⟨x,rfl⟩
  exact hsub (by rw [hgen]; exact Subgroup.mem_top x)

def lowBasis (B : Nat → Nat → Nat) (h : checkTable B = true)
    (i : Fin 3) : Kernel B h := ⟨Pi.single i 1, 0⟩

def centerBasis (B : Nat → Nat → Nat) (h : checkTable B = true)
    (i : Fin 35) : Kernel B h := G0CoordinateHom.central (Pi.single i 1)

theorem lowBasis_unpack (B : Nat → Nat → Nat) (h : checkTable B = true)
    (i : Fin 3) : unpack B h (2^i.val) 0 = lowBasis B h i := by
  apply BinaryCocycleGroup.ext
  · funext j
    change PackedBinaryRows.bit ((2^i.val).testBit j) = (Pi.single i 1 : V) j
    rw [Nat.testBit_two_pow]
    by_cases he : i = j
    · subst j
      simp [PackedBinaryRows.bit]
    · have hh : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp [hh, he, PackedBinaryRows.bit]
  · exact CrownG0Packing.central_zero

theorem centerBasis_unpack (B : Nat → Nat → Nat) (h : checkTable B = true)
    (i : Fin 35) : unpack B h 0 (2^i.val) = centerBasis B h i := by
  apply BinaryCocycleGroup.ext
  · funext j
    simp [unpack,low,centerBasis,G0CoordinateHom.central]
  · funext j
    change PackedBinaryRows.bit ((2^i.val).testBit j) = (Pi.single i 1 : Z) j
    rw [Nat.testBit_two_pow]
    by_cases he : i = j
    · subst j
      simp [PackedBinaryRows.bit]
    · have hh : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp [hh,he,PackedBinaryRows.bit]

theorem kernel_basis_generates (B : Nat → Nat → Nat) (h : checkTable B = true) :
    Subgroup.closure (Set.range (lowBasis B h) ∪ Set.range (centerBasis B h)) =
      (⊤ : Subgroup (Kernel B h)) := by
  let T := Subgroup.closure (Set.range (lowBasis B h) ∪ Set.range (centerBasis B h))
  have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hl (i : Fin 3) : lowBasis B h i ∈ T := Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
  have hc (i : Fin 35) : centerBasis B h i ∈ T := Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
  have hz (z : Z) : G0CoordinateHom.central z ∈ T := by
    have ht (s : Finset (Fin 35)) :
        G0CoordinateHom.central (∑ i ∈ s, Pi.single i (z i)) ∈ T := by
      induction s using Finset.induction_on with
      | empty => simp [G0CoordinateHom.central_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, G0CoordinateHom.central_add]
        apply T.mul_mem _ ih
        rcases hbit (z i) with h0|h1
        · simp [h0, G0CoordinateHom.central_zero]
        · rw [h1]
          exact hc i
    simpa only [Finset.univ_sum_single] using ht Finset.univ
  apply top_unique
  rintro ⟨a,z⟩ _
  let b (i : Fin 3) := if a i = 1 then lowBasis B h i else 1
  have hb (i : Fin 3) : b i ∈ T := by
    dsimp [b]
    split
    · exact hl i
    · exact T.one_mem
  let x := b 0 * b 1 * b 2
  have hx : x ∈ T := T.mul_mem (T.mul_mem (hb 0) (hb 1)) (hb 2)
  have hbase : x.base = a := by
    have hs (i : Fin 3) : (b i).base = Pi.single i (a i) := by
      rcases hbit (a i) with h0|h1
      · simp [b,h0, (by decide : (0 : ZMod 2) ≠ 1)]
      · simp [b,h1,lowBasis]
    funext j
    simp only [x, BinaryCocycleGroup.mul_base, hs, Pi.add_apply]
    fin_cases j <;> simp
  have he : (⟨a,z⟩ : Kernel B h) = x * G0CoordinateHom.central (z - x.central) := by
    apply BinaryCocycleGroup.ext
    · simp [G0CoordinateHom.central,hbase]
    · simp [G0CoordinateHom.central,(cocycleOfCheck B h).zero_right]
  rw [he]
  exact T.mul_mem hx (hz _)

end Lucchini.G0Normalizer
