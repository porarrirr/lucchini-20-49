import Lucchini.Research.G0ExtensionPresentation
import Lucchini.Research.G0SharedSigned

namespace Lucchini.G0ShortWordBridge

open LabelledCayleyReplay G0ExtensionPresentation

abbrev L := Letter (Fin 3)

def negLetter (l : L) : L := (l.1,!l.2)

def invWord (w : List L) : List L := w.reverse.map negLetter

def evaluate {G : Type*} [Group G] (g : Fin 3 → G) (w : List L) : G :=
  (w.map (signed g)).prod

variable {G H : Type*} [Group G] [Group H]

theorem evaluate_nil (g : Fin 3 → G) : evaluate g [] = 1 := rfl

theorem signed_neg (g : Fin 3 → G) (l : L) :
    signed g (negLetter l) = (signed g l)⁻¹ := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [signed,negLetter]

theorem evaluate_append (g : Fin 3 → G) (w v : List L) :
    evaluate g (w++v) = evaluate g w * evaluate g v := by
  simp only [evaluate,List.map_append,List.prod_append]

theorem evaluate_inv (g : Fin 3 → G) (w : List L) :
    evaluate g (invWord w) = (evaluate g w)⁻¹ := by
  induction w with
  | nil => simp [evaluate,invWord]
  | cons l w ih =>
    have hs : invWord (l::w) = invWord w ++ [negLetter l] := by
      simp [invWord,List.reverse_cons]
    rw [hs]
    change evaluate g (invWord w ++ [negLetter l]) = (signed g l * evaluate g w)⁻¹
    rw [evaluate_append,ih,mul_inv_rev]
    simp [evaluate,signed_neg]

theorem map_evaluate (m : G →* H) (g : Fin 3 → G) (w : List L) :
    m (evaluate g w) = evaluate (m ∘ g) w := by
  simp only [evaluate,map_list_prod,List.map_map]
  have he : (m ∘ signed g) = signed (m ∘ g) := by
    funext l
    rcases l with ⟨i,b⟩
    cases b <;> simp [signed]
  rw [he]

def x : L := (0,false)
def a : L := (1,false)
def b : L := (2,false)

def conjugatorWord : Fin 8 → List L :=
  ![[],[a],[b],[negLetter b],[a,b],[a,negLetter b],[b,b],[a,b,b]]

def translationWord (i : Fin 8) : List L :=
  conjugatorWord i ++ [x] ++ invWord (conjugatorWord i)

def commWord (i j : Fin 8) : List L :=
  invWord (translationWord i) ++ invWord (translationWord j) ++ translationWord i ++ translationWord j

def spanWord (l : List (Fin 8)) : List L := l.flatMap translationWord

def conjWord (v : L) (i : Fin 8) (span : List (Fin 8)) : List L :=
  [v] ++ translationWord i ++ [negLetter v] ++ invWord (spanWord span)

structure CheckedWords (N : Subgroup G) (g : Fin 3 → G)
    (wa wb : Fin 8 → List (Fin 8)) : Prop where
  triA : evaluate g [a,a,a] ∈ N
  triB : evaluate g [b,b,b,b,b] ∈ N
  triAB : evaluate g [a,negLetter b,a,negLetter b] ∈ N
  square : evaluate g [x,x] ∈ N
  commuting : ∀ i j : Fin 8, i < j → evaluate g (commWord i j) ∈ N
  conjA : ∀ i, evaluate g (conjWord a i (wa i)) ∈ N
  conjB : ∀ i, evaluate g (conjWord b i (wb i)) ∈ N

theorem transfer_words (f : G →* H) (N : Subgroup H) (g : Fin 3 → G) (k : Fin 3 → H)
    (h : f ∘ g = k) (wa wb : Fin 8 → List (Fin 8)) (hc : CheckedWords N k wa wb) :
    CheckedWords (N.comap f) g wa wb := by
  have lift (w : List L) (hw : evaluate k w ∈ N) : evaluate g w ∈ N.comap f := by
    change f (evaluate g w) ∈ N
    rwa [map_evaluate,h]
  exact ⟨lift _ hc.triA,lift _ hc.triB,lift _ hc.triAB,lift _ hc.square,
    fun i j hij => lift _ (hc.commuting i j hij),fun i => lift _ (hc.conjA i),
    fun i => lift _ (hc.conjB i)⟩

theorem evaluate_conjugator (g : Fin 3 → G) (i : Fin 8) :
    evaluate g (conjugatorWord i) = conjugators (g 1) (g 2) i := by
  fin_cases i <;> simp [evaluate,conjugatorWord,conjugators,signed,a,b,negLetter,pow_two]

theorem evaluate_translation (g : Fin 3 → G) (i : Fin 8) :
    evaluate g (translationWord i) = translationWords (g 1) (g 2) (g 0) i := by
  simp only [translationWord,evaluate_append,evaluate_inv,evaluate_conjugator]
  simp [evaluate,translationWords,x,signed]

theorem evaluate_span (g : Fin 3 → G) (l : List (Fin 8)) :
    evaluate g (spanWord l) ∈ Subgroup.closure (Set.range (translationWords (g 1) (g 2) (g 0))) := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons i l ih =>
    change evaluate g (translationWord i ++ spanWord l) ∈ _
    rw [evaluate_append,evaluate_translation]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,rfl⟩) ih

theorem evaluate_comm (g : Fin 3 → G) (i j : Fin 8) :
    evaluate g (commWord i j) =
      (translationWords (g 1) (g 2) (g 0) i)⁻¹ * (translationWords (g 1) (g 2) (g 0) j)⁻¹ *
        translationWords (g 1) (g 2) (g 0) i * translationWords (g 1) (g 2) (g 0) j := by
  simp only [commWord,evaluate_append,evaluate_inv,evaluate_translation]

theorem evaluate_conj (g : Fin 3 → G) (v : L) (i : Fin 8) (l : List (Fin 8)) :
    evaluate g (conjWord v i l) = signed g v * translationWords (g 1) (g 2) (g 0) i *
      (signed g v)⁻¹ * (evaluate g (spanWord l))⁻¹ := by
  simp only [conjWord,evaluate_append,evaluate_inv,evaluate_translation]
  simp [evaluate,signed_neg]

theorem short_of_checked_words (N : Subgroup G) [N.Normal] (g : Fin 3 → G)
    (wa wb : Fin 8 → List (Fin 8)) (hc : CheckedWords N g wa wb) :
    ShortRelations N (g 1) (g 2) (g 0) (translationWords (g 1) (g 2) (g 0)) := by
  apply short_relations_from_checked_words
  · simpa [evaluate,x,signed,pow_two] using hc.square
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · simpa only [evaluate_comm] using hc.commuting i j h
    · have hrev := N.inv_mem (hc.commuting j i h)
      rw [evaluate_comm,mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv] at hrev
      simpa only [mul_assoc] using hrev
  · intro i
    refine ⟨evaluate g (spanWord (wa i)),evaluate_span g _,?_⟩
    simpa only [evaluate_conj,show signed g a = g 1 from rfl] using hc.conjA i
  · intro i
    refine ⟨evaluate g (spanWord (wb i)),evaluate_span g _,?_⟩
    simpa only [evaluate_conj,show signed g b = g 2 from rfl] using hc.conjB i
  · simpa [evaluate,a,signed,pow_succ,mul_assoc] using hc.triA
  · simpa [evaluate,b,signed,pow_succ,mul_assoc] using hc.triB
  · simpa [evaluate,a,b,signed,negLetter,pow_two,mul_assoc] using hc.triAB

end Lucchini.G0ShortWordBridge
