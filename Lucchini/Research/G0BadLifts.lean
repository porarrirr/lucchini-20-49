module

public import Lucchini.Research.G0CoordinateHom
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Lucchini.G0BadLifts

open G0CoordinateHom

variable {M V Z : Type*} [Group M] [AddCommGroup V] [AddCommGroup Z]
variable {B : BinaryCocycle V Z}

/-- The norm for four successive conjugates of a central direction. -/
def normFour (α : Z →+ Z) : Z →+ Z :=
  AddMonoidHom.id Z + α + α.comp α + α.comp (α.comp α)

theorem normFour_apply (α : Z →+ Z) (z : Z) :
    normFour α z = z + α z + α (α z) + α (α (α z)) := rfl

/-- Fourth powers of lifts depend on only one parity representative and
the additive norm of the central part. -/
theorem fourth_of_central_coset (φ : BinaryCocycleGroup B →* M) (g : M)
    (α : Z →+ Z)
    (hmove : ∀ z, g * φ (central z) = φ (central (α z)) * g)
    (hnorm : ∀ z, normFour α z = 0)
    (hreps : ∀ v : V, (φ ⟨v, 0⟩ * g) ^ 4 = 1)
    (k : BinaryCocycleGroup B) : (φ k * g) ^ 4 = 1 := by
  let C (z : Z) := φ (central z)
  let R := φ ⟨k.base, 0⟩ * g
  have hzero : C 0 = 1 := by simp [C, central_zero]
  have hadd (x y : Z) : C (x+y) = C x * C y := by simp [C, central_add]
  have hcomm (z : Z) :
      φ ⟨k.base, 0⟩ * C z = C z * φ ⟨k.base, 0⟩ := by
    have h := congrArg φ ((central_commute (B := B) z ⟨k.base, 0⟩).eq.symm)
    simpa only [map_mul] using h
  have hshift (z : Z) : R * C z = C (α z) * R := by
    change (φ ⟨k.base, 0⟩ * g) * C z = C (α z) * (φ ⟨k.base, 0⟩ * g)
    rw [mul_assoc, hmove z, ← mul_assoc, hcomm, mul_assoc]
  have hshift2 (z : Z) : R ^ 2 * C z = C (α (α z)) * R ^ 2 := by
    rw [pow_two, mul_assoc, hshift, ← mul_assoc, hshift, mul_assoc]
  have hsquare (r : M) (a b : Z) (hm : r * C a = C b * r) :
      (C a * r)^2 = C (a+b) * r^2 := by
    calc
      (C a * r)^2 = C a * (r * C a) * r := by simp only [pow_two, mul_assoc]
      _ = (C a * C b) * (r*r) := by rw [hm]; simp only [mul_assoc]
      _ = C (a+b) * r^2 := by rw [← hadd, ← pow_two]
  have h4 (z : Z) :
      (C z * R) ^ 4 = C (normFour α z) * R ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsquare R z (α z) (hshift z),
      hsquare (R^2) (z + α z) _ (hshift2 (z + α z)), ← pow_mul, normFour_apply]
    congr 2
    simp only [map_add]
    abel
  have hk : k = central k.central * (⟨k.base, 0⟩ : BinaryCocycleGroup B) := by
    ext <;> simp [central, B.zero_left]
  calc
    (φ k * g) ^ 4 = (C k.central * R) ^ 4 := by
      rw [show φ k * g = C k.central * R from by
        change φ k * g = φ (central k.central) * (φ ⟨k.base, 0⟩ * g)
        rw [← mul_assoc, ← map_mul, ← hk]]
    _ = 1 := by rw [h4, hnorm, hzero, one_mul, hreps k.base]

/-- Each vector is the sum of the coordinate directions selected by its bits.
A linear norm therefore vanishes if it vanishes on the basis. -/
theorem additive_zero_of_bit_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) →+ Z) (h : ∀ i, f (Pi.single i 1) = 0)
    (v : ι → ZMod 2) : f v = 0 := by
  classical
  have hv : (∑ i : ι, Pi.single i (v i)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hv, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : v i = 0 ∨ v i = 1 := by
    have hv' : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact hv' (v i)
  rcases hi with h0 | h1
  · rw [h0, Pi.single_zero, map_zero]
  · rw [h1, h]

/-- A coordinate calculation on the central basis verifies conjugation
on the entire central subgroup. -/
theorem central_moves_of_bit_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B' : BinaryCocycle V (ι → ZMod 2)}
    (φ : BinaryCocycleGroup B' →* M) (g : M) (α : (ι → ZMod 2) →+ (ι → ZMod 2))
    (hmove : ∀ i, g * φ (central (Pi.single i 1)) =
      φ (central (α (Pi.single i 1))) * g)
    (z : ι → ZMod 2) : g * φ (central z) = φ (central (α z)) * g := by
  classical
  let C (z : ι → ZMod 2) := φ (central z)
  have hzero : C 0 = 1 := by simp [C, central_zero]
  have hadd (x y : ι → ZMod 2) : C (x+y) = C x * C y := by simp [C, central_add]
  have hbit (i : ι) : g * C (Pi.single i (z i)) = C (α (Pi.single i (z i))) * g := by
    have hv : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hv (z i) with h0 | h1
    · rw [h0, Pi.single_zero, map_zero, hzero, mul_one, one_mul]
    · rw [h1]
      exact hmove i
  have hsum (s : Finset ι) :
      g * C (∑ i ∈ s, Pi.single i (z i)) = C (α (∑ i ∈ s, Pi.single i (z i))) * g := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, map_zero, hzero, mul_one, one_mul]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, map_add, hadd, hadd, ← mul_assoc, hbit, mul_assoc, ih,
        mul_assoc]
  have hz : (∑ i : ι, Pi.single i (z i)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [hz] using hsum Finset.univ

/-- Two lifts of the same quotient element differ by a kernel element on
the left. -/
theorem mul_inv_mem_ker {Q : Type*} [Group Q] (π : M →* Q) {y t : M}
    (h : π y = π t) : y * t⁻¹ ∈ π.ker := by
  change π (y * t⁻¹) = 1
  simp [h]

/-- Transport the verified fourth power at a selected representative to its
entire fiber, using the certified description of the kernel. -/
theorem fourth_of_same_image {Q : Type*} [Group Q] (π : M →* Q)
    (φ : BinaryCocycleGroup B →* M) (hker : π.ker ≤ φ.range)
    {y t : M} (heq : π y = π t)
    (h : ∀ k : BinaryCocycleGroup B, (φ k * t)^4 = 1) : y^4 = 1 := by
  obtain ⟨k, hk⟩ := hker (mul_inv_mem_ker π heq)
  have h' := h k
  rw [hk, mul_assoc, inv_mul_cancel, mul_one] at h'
  exact h'

/-- Transport a verified fourth-power condition for one fiber to every
conjugate fiber. The conjugator belongs to the group containing the lifts. -/
theorem fourth_of_conjugate_image {Q : Type*} [Group Q] (π : M →* Q)
    (φ : BinaryCocycleGroup B →* M) (hker : π.ker ≤ φ.range)
    {y t c : M} (heq : π y = π c * π t * (π c)⁻¹)
    (h : ∀ k : BinaryCocycleGroup B, (φ k * t)^4 = 1) : y^4 = 1 := by
  have hδ : π (c⁻¹ * y * c) = π t := by
    simp [heq, mul_assoc]
  have hy := fourth_of_same_image π φ hker hδ h
  apply (MulAut.conj c⁻¹).injective
  rw [map_pow, map_one]
  simpa only [MulAut.conj_apply, inv_inv] using hy

end Lucchini.G0BadLifts
