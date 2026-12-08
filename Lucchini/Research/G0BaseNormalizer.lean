module

public import Lucchini.Research.G0ActualBase
public import Lucchini.Research.CrownShortPresentation

@[expose] public section

namespace Lucchini.ActualG0Data

open CrownG0Packing

theorem packed_center_basis (j : Fin 35) :
    fromPacked (8 * 2 ^ j.val) = G0CoordinateHom.central (Pi.single j 1) := by
  unfold fromPacked unpack G0CoordinateHom.central
  rw [show (8 * 2 ^ j.val) % 8 = 0 by omega, show (8 * 2 ^ j.val) / 8 = 2 ^ j.val by omega]
  apply BinaryCocycleGroup.ext
  · funext i
    simp [low]
  · funext i
    change PackedBinaryRows.bit ((2 ^ j.val).testBit i.val) = ((Pi.single j (1 : ZMod 2) : Fin 35 → ZMod 2) i)
    rw [Nat.testBit_two_pow]
    by_cases h : j = i
    · subst i
      simp [PackedBinaryRows.bit]
    · have hval : j.val ≠ i.val := fun he => h (Fin.ext he)
      simp [h, hval, PackedBinaryRows.bit]

theorem kernel_mem_of_packed_basis (T : Subgroup K)
    (hLow : ∀ i : Fin 8, fromPacked i.val ∈ T)
    (hCenter : ∀ j : Fin 35, fromPacked (8 * 2 ^ j.val) ∈ T)
    (k : K) : k ∈ T := by
  let C : AddSubmonoid Z :=
    { carrier := {z | G0CoordinateHom.central (B := cocycleOfCheck B table_ok) z ∈ T}
      zero_mem' := by
        change G0CoordinateHom.central (B := cocycleOfCheck B table_ok) 0 ∈ T
        rw [G0CoordinateHom.central_zero]
        exact T.one_mem
      add_mem' := by
        intro a b ha hb
        change G0CoordinateHom.central (B := cocycleOfCheck B table_ok) (a + b) ∈ T
        rw [G0CoordinateHom.central_add]
        exact T.mul_mem ha hb }
  have hc (z : Z) : G0CoordinateHom.central (B := cocycleOfCheck B table_ok) z ∈ T := by
    change z ∈ C
    have hz : (∑ j : Fin 35, Pi.single j (z j)) = z := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hz]
    apply C.sum_mem
    intro j _
    have hj : z j = 0 ∨ z j = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z j)
    rcases hj with h | h
    · rw [h, Pi.single_zero]
      exact C.zero_mem
    · rw [h]
      change G0CoordinateHom.central (B := cocycleOfCheck B table_ok) (Pi.single j 1) ∈ T
      rw [← packed_center_basis]
      exact hCenter j
  have hv : (⟨k.base, 0⟩ : K) ∈ T := by
    let i : Fin 8 := ⟨enc3 k.base, enc3_lt _⟩
    have hh : low (enc3 k.base) = k.base :=
      (by decide : ∀ v : V, low (enc3 v) = v) k.base
    have hd : fromPacked i.val = (⟨k.base, 0⟩ : K) := by
      unfold fromPacked unpack
      rw [Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
      rw [central_zero]
      exact BinaryCocycleGroup.ext hh rfl
    exact hd ▸ hLow i
  have he : G0CoordinateHom.central k.central * (⟨k.base, 0⟩ : K) = k := by
    ext <;> simp [G0CoordinateHom.central, (cocycleOfCheck B table_ok).zero_left]
  exact he ▸ T.mul_mem (hc k.central) hv

theorem normalizes_of_packed_basis (w : LabelledWreath CrownF4.Q K)
    (hLow : ∀ i : Fin 8, ∃ t : K, w * baseHom (fromPacked i.val) = baseHom t * w)
    (hCenter : ∀ j : Fin 35, ∃ t : K,
      w * baseHom (fromPacked (8 * 2 ^ j.val)) = baseHom t * w) :
    w ∈ Subgroup.normalizer (baseHom.range : Set (LabelledWreath CrownF4.Q K)) := by
  let P := baseHom.range.comap (((MulAut.conj w).toMonoidHom).comp baseHom)
  have hP (k : K) (hk : ∃ t : K, w * baseHom k = baseHom t * w) : k ∈ P := by
    obtain ⟨t, ht⟩ := hk
    change (MulAut.conj w) (baseHom k) ∈ baseHom.range
    refine ⟨t, ?_⟩
    rw [MulAut.conj_apply, ht, mul_inv_cancel_right]
  apply CrownShortPresentation.mem_normalizer_of_conj_mem
  rintro _ ⟨k, rfl⟩
  exact kernel_mem_of_packed_basis P (fun i => hP _ (hLow i)) (fun j => hP _ (hCenter j)) k

end Lucchini.ActualG0Data
