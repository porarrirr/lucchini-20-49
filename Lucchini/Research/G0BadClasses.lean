module

public import Lucchini.Research.G0BadClassData

@[expose] public section

namespace Lucchini.G0BadClasses

open CrownF4 G0BadKeys G0BadClassData

set_option maxRecDepth 12000

theorem valid_representatives :
    ∀ i : Fin 21, validKey (repKey i.val) = true := by decide +kernel

def badReps (i : Fin 21) : Q :=
  ofKey (repKey i.val) (valid_representatives i)

theorem badReps_key (i : Fin 21) : crownKey (badReps i) = repKey i.val :=
  crownKey_ofKey _ _

theorem badReps_bad (i : Fin 21) : (badReps i)^4 = 1 ∧ ¬ good (badReps i) := by
  have hc : ∀ j : Fin 21, badKey (repKey j.val) = true := by decide +kernel
  apply (badKey_spec _).mp
  rw [badReps_key]
  exact hc i

set_option maxHeartbeats 0 in
theorem matrixRows_cover :
    ∀ h : Fin 256, detKey h.val = 1 → ∃ i : Fin 60, matrixRows i = h.val := by
  decide +kernel

theorem crownKey_cases (q : Q) :
    ∃ (i : Fin 60) (t : Fin 256), crownKey q = (t.val, matrixRows i) := by
  have hv := valid_crownKey q
  simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨i, hi⟩ := matrixRows_cover ⟨(crownKey q).2, hv.1.2⟩ hv.2
  exact ⟨i, ⟨(crownKey q).1, hv.1.1⟩, Prod.ext rfl hi.symm⟩

theorem bad_reps_cover (q : Q) (hq : q^4 = 1) (hbad : ¬ good q) :
    q = 1 ∨ ∃ (i : Fin 21) (c : Q), q = c * badReps i * c⁻¹ := by
  by_cases hn : q = 1
  · exact Or.inl hn
  apply Or.inr
  have hv := valid_crownKey q
  simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨i, hi⟩ := matrixRows_cover ⟨(crownKey q).2, hv.1.2⟩ hv.2
  have hc := List.all_eq_true.mp (checkedRows i) (crownKey q).1 (List.mem_range.mpr hv.1.1)
  change checkEntry repKey ((crownKey q).1, matrixRows i)
    ((rows i)[(crownKey q).1]?.getD 0) = true at hc
  rw [hi] at hc
  exact checkEntry_sound badReps repKey (fun j => (badReps_key j).symm) q _
    hc ((badKey_spec q).mpr ⟨hq,hbad⟩) hn

end Lucchini.G0BadClasses
