module

public import Lucchini.Research.G0WreathCriterion
public import Lucchini.Research.LabelledCayleyReplay
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace Lucchini.G0ShortRelations

open LabelledCayleyReplay
open scoped commutatorElement

abbrev Word := List (Letter (Fin 3))

/-- The crown marking orders the lifts as X, A, B. A true sign denotes inversion. -/
def xLetter : Letter (Fin 3) := (0, false)
def aLetter : Letter (Fin 3) := (1, false)
def bLetter : Letter (Fin 3) := (2, false)
def bInverse : Letter (Fin 3) := (2, true)

def inverse (w : Word) : Word := w.reverse.map fun i => (i.1, !i.2)

def conjugateWord (h w : Word) : Word := h ++ w ++ inverse h

def translationWord (i : Fin 8) : Word :=
  conjugateWord
    (![[], [aLetter], [bLetter], [bInverse], [aLetter, bLetter],
       [aLetter, bInverse], [bLetter, bLetter], [aLetter, bLetter, bLetter]] i)
    [xLetter]

def commutatorWord (i j : Fin 8) : Word :=
  inverse (translationWord i) ++ inverse (translationWord j) ++
    translationWord i ++ translationWord j

/-- Binary indices of the translation words on the right side of the
conjugation rules. These are assignments checked by the relators. -/
def rhsA (i : Fin 8) : List (Fin 8) :=
  ![[1], [0,1], [4], [5], [2,4], [3,5], [7], [6,7]] i

def rhsB (i : Fin 8) : List (Fin 8) :=
  ![[2], [2,5], [6], [0], [1,6], [0,1,4,5,7], [0,2,3,6], [0,2,3,4,6]] i

def correctionWord (g : Letter (Fin 3)) (i : Fin 8) (rhs : List (Fin 8)) : Word :=
  conjugateWord [g] (translationWord i) ++ inverse (rhs.flatMap translationWord)

def indices : List (Fin 8) := List.ofFn id

def triangleWords : List Word :=
  [[aLetter, aLetter, aLetter], [bLetter, bLetter, bLetter, bLetter, bLetter],
    [aLetter, bInverse, aLetter, bInverse], [xLetter, xLetter]]

def relators : List Word :=
  triangleWords ++ indices.flatMap (fun i =>
    (indices.filter fun j => i < j).map (commutatorWord i)) ++
  indices.map (fun i => correctionWord aLetter i (rhsA i)) ++
  indices.map (fun i => correctionWord bLetter i (rhsB i))

theorem relators_length : relators.length = 48 := by decide

theorem mem_commutatorWord {i j : Fin 8} (h : i < j) : commutatorWord i j ∈ relators := by
  have hi : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : j ∈ indices := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hz : commutatorWord i j ∈ indices.flatMap (fun i =>
      (indices.filter fun j => i < j).map (commutatorWord i)) :=
    List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, by simp [hj, h], rfl⟩⟩
  simp only [relators, List.mem_append]
  exact Or.inl (Or.inl (Or.inr hz))

theorem mem_correctionA (i : Fin 8) : correctionWord aLetter i (rhsA i) ∈ relators := by
  have hi : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
  simp only [relators, List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩))

theorem mem_correctionB (i : Fin 8) : correctionWord bLetter i (rhsB i) ∈ relators := by
  have hi : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
  simp only [relators, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩)

variable {T U : Type} [Group T] [Group U]

def eval (A B X : T) (w : Word) : T := (w.map (signed (![X, A, B] : Fin 3 → T))).prod

@[simp] theorem eval_nil (A B X : T) : eval A B X [] = 1 := rfl

@[simp] theorem eval_append (A B X : T) (u v : Word) :
    eval A B X (u ++ v) = eval A B X u * eval A B X v := by
  simp [eval]

theorem eval_inverse (A B X : T) (w : Word) :
    eval A B X (inverse w) = (eval A B X w)⁻¹ := by
  induction w with
  | nil => simp [inverse]
  | cons j w ih =>
    have hi : inverse (j :: w) = inverse w ++ [(j.1, !j.2)] := by simp [inverse]
    rw [hi, eval_append, ih]
    rcases j with ⟨j, b⟩
    cases b <;> simp [eval, signed, mul_inv_rev]

theorem eval_map (f : T →* U) (A B X : T) (w : Word) :
    f (eval A B X w) = eval (f A) (f B) (f X) w := by
  simp only [eval, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨j,b⟩ _
  cases b <;> fin_cases j <;> simp [signed]

@[simp] theorem eval_a (A B X : T) : eval A B X [aLetter] = A := by
  simp [eval, signed, aLetter]

@[simp] theorem eval_b (A B X : T) : eval A B X [bLetter] = B := by
  simp [eval, signed, bLetter]

@[simp] theorem eval_x (A B X : T) : eval A B X [xLetter] = X := by
  simp [eval, signed, xLetter]

theorem eval_b_inverse (A B X : T) : eval A B X [bInverse] = B⁻¹ := by
  simp [eval, signed, bInverse]

theorem eval_conjugate (A B X : T) (h w : Word) :
    eval A B X (conjugateWord h w) = (MulAut.conj (eval A B X h)) (eval A B X w) := by
  simp [conjugateWord, eval_inverse, MulAut.conj_apply, mul_assoc]

theorem eval_translation_rhs (A B X : T) (r : List (Fin 8)) :
    eval A B X (r.flatMap translationWord) ∈
      Subgroup.closure (Set.range fun i => eval A B X (translationWord i)) := by
  induction r with
  | nil => exact Subgroup.one_mem _
  | cons i r ih =>
    rw [List.flatMap_cons, eval_append]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,rfl⟩) ih

theorem head_word (w : Word) (h : w ∈ triangleWords) : w ∈ relators := by
  simp only [relators, List.mem_append]
  exact Or.inl (Or.inl (Or.inl h))

def crownRelations_of_evaluations (A B X : T)
    (h : ∀ w ∈ relators, eval A B X w = 1) :
    G0WreathCriterion.CrownRelations A B X := by
  let tr i := eval A B X (translationWord i)
  have hx : X * X = 1 := by
    simpa [eval, signed, xLetter] using
      h [xLetter,xLetter] (head_word _ (by simp [triangleWords]))
  refine ⟨tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.subset_closure ⟨0, by simp [tr, translationWord, conjugateWord, inverse]⟩
  · intro i
    simp only [tr, translationWord, eval_conjugate, eval_x, ← map_mul, hx, map_one]
  · intro i j hij
    have hin (i j : Fin 8) (hij : i < j) : Commute (tr i) (tr j) := by
      have hc := h _ (mem_commutatorWord hij)
      simp only [commutatorWord, eval_append, eval_inverse] at hc
      have he : ⁅(tr i)⁻¹, (tr j)⁻¹⁆ = 1 := by
        simpa [commutatorElement_def, mul_assoc, tr] using hc
      exact Commute.inv_inv_iff.mp (commutatorElement_eq_one_iff_commute.mp he)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hin _ _ hlt
    · exact (hin _ _ hgt).symm
  · intro i
    have hc := h _ (mem_correctionA i)
    simp only [correctionWord, eval_append, eval_inverse, eval_conjugate, eval_a] at hc
    rw [eq_of_mul_inv_eq_one hc]
    exact eval_translation_rhs A B X _
  · intro i
    have hc := h _ (mem_correctionB i)
    simp only [correctionWord, eval_append, eval_inverse, eval_conjugate, eval_b] at hc
    rw [eq_of_mul_inv_eq_one hc]
    exact eval_translation_rhs A B X _
  · simpa [eval, signed, aLetter, pow_succ, mul_assoc] using
      h [aLetter,aLetter,aLetter] (head_word _ (by simp [triangleWords]))
  · simpa [eval, signed, bLetter, pow_succ, mul_assoc] using
      h [bLetter,bLetter,bLetter,bLetter,bLetter] (head_word _ (by simp [triangleWords]))
  · simpa [eval, signed, aLetter, bInverse, pow_two, mul_assoc] using
      h [aLetter,bInverse,aLetter,bInverse] (head_word _ (by simp [triangleWords]))

def crownRelations_of_mapped_evaluations (f : T →* U) (A B X : T)
    (h : ∀ w ∈ relators, f (eval A B X w) = 1) :
    G0WreathCriterion.CrownRelations (f A) (f B) (f X) := by
  apply crownRelations_of_evaluations
  intro w hw
  rw [← eval_map]
  exact h w hw

def crownRelations_of_quotient_membership (S : Subgroup T) [S.Normal] (A B X : T)
    (h : ∀ w ∈ relators, eval A B X w ∈ S) :
    G0WreathCriterion.CrownRelations (QuotientGroup.mk' S A) (QuotientGroup.mk' S B)
      (QuotientGroup.mk' S X) :=
  crownRelations_of_mapped_evaluations (QuotientGroup.mk' S) A B X
    (fun w hw => (QuotientGroup.eq_one_iff _).2 (h w hw))

end Lucchini.G0ShortRelations
