module

public import Lucchini.Research.G0PackedObligations

@[expose] public section

namespace Lucchini.G0ChecksPlan

open G0PackedObligations G0CertificateWords G0CertificateChecks G0CertificateEval
open ActualG0Data (B K W lift baseHom fromPacked actionLow actionCenter move_of_check
  normalizes_of_packed_basis fourth_of_low_and_norm refutation)
open CrownF4 (Q crownKey)
open G0BadClasses (badReps)

def normalCase (r : Nat) (i : Fin 3) (j : Fin 43) : Bool :=
  if h : j.val < 8 then
    decide (normalRow i j.val (actionLow i ⟨j.val,h⟩) r)
  else
    let k : Fin 35 := ⟨j.val-8, by omega⟩
    decide (normalRow i (8*2^k.val) (actionCenter i k) r)

def relCase (r : Nat) (i : Fin 48) : Bool :=
  decide (relRow relatorWords[i.val]! relatorCoeff[i.val]! r)

def badWord (i : Fin 21) : Word := badWords[i.val]!

def fourthCase (r : Nat) (i : Fin 21) (v : Fin 8) : Bool :=
  decide (fourthRow i (badWord i) v.val r)

def normCase (r : Nat) (i : Fin 21) (j : Fin 35) : Bool :=
  decide (normRowCheck i j r)

def allFin {n : Nat} (f : Fin n → Bool) : Bool := (List.ofFn f).all id

theorem allFin_sound {n : Nat} {f : Fin n → Bool} (h : allFin f = true) (i : Fin n) :
    f i = true := List.all_eq_true.mp h (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

def normalBlock (r : Nat) : Bool := allFin fun i => allFin (normalCase r i)
def relationBlock (r : Nat) : Bool := allFin (relCase r)
def fourthBlock (r : Nat) : Bool := allFin fun i => allFin (fourthCase r i)
def normBlock (r : Nat) : Bool := allFin fun i => allFin (normCase r i)

theorem relator_list : G0ShortRelations.relators = relatorWords.toList := by decide +kernel

theorem relator_end (i : Fin 48) :
    (walk B inLabel (0,65) relatorWords[i.val]!).1 = (0,65) := by
  fin_cases i <;> decide +kernel

theorem badWord_end (i : Fin 21) : (evalWord (badWord i)).right = badReps i := by
  apply eval_right_of_check
  rw [G0BadClasses.badReps_key]
  fin_cases i <;> decide +kernel

theorem refute_of_blocks
    (hNormal : ∀ r ∈ rowKeys, normalBlock r = true)
    (hRel : ∀ r ∈ rowKeys, relationBlock r = true)
    (hFourth : ∀ r ∈ rowKeys, fourthBlock r = true)
    (hCenter : ∀ r ∈ rowKeys, normBlock r = true) :
    ¬ Kourovka.«20.49».kourovka_20_49 := by
  refine refutation ?_ ?_ badWord badWord_end ?_
  · intro i
    apply normalizes_of_packed_basis (lift i)
    · intro j
      refine ⟨fromPacked (actionLow i j),move_of_check i _ _ ?_⟩
      intro q
      apply normalRow_sound
      have h := allFin_sound (allFin_sound (hNormal _ (key_row q)) i)
        (⟨j.val, by omega⟩ : Fin 43)
      simpa [normalCase, j.isLt] using h
    · intro j
      refine ⟨fromPacked (actionCenter i j), move_of_check i _ _ ?_⟩
      intro q
      apply normalRow_sound
      have h := allFin_sound (allFin_sound (hNormal _ (key_row q)) i)
        (⟨j.val+8, by omega⟩ : Fin 43)
      simpa [normalCase] using h
  · intro w hw
    have hlen : relatorWords.size = 48 := by decide
    rw [relator_list, Array.mem_toList_iff] at hw
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hw
    let i : Fin 48 := ⟨idx, hlen ▸ hidx⟩
    refine ⟨fromPacked relatorCoeff[idx]!,?_⟩
    symm
    rw [← getElem!_pos relatorWords idx hidx]
    apply relRow_sound _ _ (relator_end i)
    intro r hr
    exact of_decide_eq_true (allFin_sound (hRel r hr) i)
  · intro i k
    apply fourth_of_low_and_norm
    · intro j
      apply fourthRow_sound i _ _ (badWord_end i)
      intro r hr
      exact of_decide_eq_true (allFin_sound (allFin_sound (hFourth r hr) i) j)
    · intro q j
      rw [badWord_end i]
      apply normRow_sound
      exact of_decide_eq_true (allFin_sound (allFin_sound (hCenter _ (key_row q)) i) j)

end Lucchini.G0ChecksPlan
