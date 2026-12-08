module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.List.Infix

@[expose] public section

namespace Lucchini.Triangle235

variable {G : Type*} [Group G]

def eval (a b : G) (w : List Bool) : G :=
  (w.map fun i => if i then b else a).prod

theorem eval_append (a b : G) (w v : List Bool) :
    eval a b (w ++ v) = eval a b w * eval a b v := by
  simp [eval]

theorem context (a b : G) (p l r s : List Bool) (h : eval a b l = eval a b r) :
    eval a b (p ++ l ++ s) = eval a b (p ++ r ++ s) := by
  simp only [eval_append, h]

theorem rule0 (a b : G) (ha : a^3 = 1) : eval a b [false,false,false] = eval a b [] := by
  simpa [eval, pow_succ, mul_assoc] using ha

theorem rule1 (a b : G) (hb : b^5 = 1) : eval a b [true,true,true,true,true] = eval a b [] := by
  simpa [eval, pow_succ, mul_assoc] using hb

theorem rule2 (a b : G) (hab : (a*b)^2 = 1) : eval a b [false,true,false,true] = eval a b [] := by
  simpa [eval, pow_two, mul_assoc] using hab

theorem rule3 (a b : G) (ha : a^3 = 1) (_hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,false,true] = eval a b [false,false] := by
  calc
    _ = eval a b [false,false,false,true,false,true] := (context a b [] [false,false,false] [] [true,false,true] (rule0 a b ha)).symm
    _ = eval a b [false,false] := (context a b [false,false] [false,true,false,true] [] [] (rule2 a b hab))

theorem rule4 (a b : G) (_ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,true,true,true] = eval a b [false,true,false] := by
  calc
    _ = eval a b [false,true,false,true,true,true,true,true] := (context a b [] [false,true,false,true] [] [true,true,true,true] (rule2 a b hab)).symm
    _ = eval a b [false,true,false] := (context a b [false,true,false] [true,true,true,true,true] [] [] (rule1 a b hb))

theorem rule5 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [false,true,false,false,true,false] = eval a b [true,true,true] := by
  calc
    _ = eval a b [false,true,false,true,true,true,true] := (context a b [false,true,false] [true,true,true,true] [false,true,false] [] (rule4 a b ha hb hab)).symm
    _ = eval a b [true,true,true] := (context a b [] [false,true,false,true] [] [true,true,true] (rule2 a b hab))

theorem rule6 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,false,false,true,false] = eval a b [false,false,true,true,true] := by
  calc
    _ = eval a b [true,false,true,true,true,true] := (context a b [true,false] [true,true,true,true] [false,true,false] [] (rule4 a b ha hb hab)).symm
    _ = eval a b [false,false,true,true,true] := (context a b [] [true,false,true] [false,false] [true,true,true] (rule3 a b ha hb hab))

theorem rule7 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,true,true,false,false] = eval a b [false,true,false,false,true] := by
  calc
    _ = eval a b [true,true,true,true,false,true] := (context a b [true,true,true] [true,false,true] [false,false] [] (rule3 a b ha hb hab)).symm
    _ = eval a b [false,true,false,false,true] := (context a b [] [true,true,true,true] [false,true,false] [false,true] (rule4 a b ha hb hab))

theorem rule8 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,true,false,false,true,true,true] = eval a b [false,true,false,false,true,true,false] := by
  calc
    _ = eval a b [true,true,true,false,false,true,false] := (context a b [true,true] [true,false,false,true,false] [false,false,true,true,true] [] (rule6 a b ha hb hab)).symm
    _ = eval a b [false,true,false,false,true,true,false] := (context a b [] [true,true,true,false,false] [false,true,false,false,true] [true,false] (rule7 a b ha hb hab))

theorem rule9 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [false,true,false,false,true,true,false,false,true] = eval a b [true,true,false,false,true,true,false,false] := by
  calc
    _ = eval a b [true,true,false,false,true,true,true,false,true] := (context a b [] [true,true,false,false,true,true,true] [false,true,false,false,true,true,false] [false,true] (rule8 a b ha hb hab)).symm
    _ = eval a b [true,true,false,false,true,true,false,false] := (context a b [true,true,false,false,true,true] [true,false,true] [false,false] [] (rule3 a b ha hb hab))

theorem rule10 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [false,false,true,true,false,false,true,true,false,false] = eval a b [true,false,false,true,true,false,false,true] := by
  calc
    _ = eval a b [false,false,false,true,false,false,true,true,false,false,true] := (context a b [false,false] [false,true,false,false,true,true,false,false,true] [true,true,false,false,true,true,false,false] [] (rule9 a b ha hb hab)).symm
    _ = eval a b [true,false,false,true,true,false,false,true] := (context a b [] [false,false,false] [] [true,false,false,true,true,false,false,true] (rule0 a b ha))

theorem rule11 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,true,false,false,true,true,false,false,true,true] = eval a b [false,true,true,false,false,true,true,false] := by
  calc
    _ = eval a b [false,true,false,false,true,true,false,false,true,true,true] := (context a b [] [false,true,false,false,true,true,false,false,true] [true,true,false,false,true,true,false,false] [true,true] (rule9 a b ha hb hab)).symm
    _ = eval a b [false,true,false,false,false,true,false,false,true,true,false] := (context a b [false,true,false,false] [true,true,false,false,true,true,true] [false,true,false,false,true,true,false] [] (rule8 a b ha hb hab))
    _ = eval a b [false,true,true,false,false,true,true,false] := (context a b [false,true] [false,false,false] [] [true,false,false,true,true,false] (rule0 a b ha))

theorem rule12 (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    eval a b [true,false,false,true,true,false,false,true,true,false] = eval a b [false,true,true,false,false,true,true,false,false,true] := by
  calc
    _ = eval a b [false,false,true,true,false,false,true,true,false,false,true,false] := (context a b [] [false,false,true,true,false,false,true,true,false,false] [true,false,false,true,true,false,false,true] [true,false] (rule10 a b ha hb hab)).symm
    _ = eval a b [false,false,true,true,false,false,true,false,false,true,true,true] := (context a b [false,false,true,true,false,false,true] [true,false,false,true,false] [false,false,true,true,true] [] (rule6 a b ha hb hab))
    _ = eval a b [false,false,true,false,false,true,true,true,false,true,true,true] := (context a b [false,false,true] [true,false,false,true,false] [false,false,true,true,true] [false,true,true,true] (rule6 a b ha hb hab))
    _ = eval a b [false,false,true,false,false,true,true,false,false,true,true] := (context a b [false,false,true,false,false,true,true] [true,false,true] [false,false] [true,true] (rule3 a b ha hb hab))
    _ = eval a b [false,true,true,false,false,true,true,false,false,true] := (context a b [false] [false,true,false,false,true,true,false,false,true] [true,true,false,false,true,true,false,false] [true] (rule9 a b ha hb hab))

def rules : List (List Bool × List Bool) := [
  ([false,false,false],[]),
  ([true,true,true,true,true],[]),
  ([false,true,false,true],[]),
  ([true,false,true],[false,false]),
  ([true,true,true,true],[false,true,false]),
  ([false,true,false,false,true,false],[true,true,true]),
  ([true,false,false,true,false],[false,false,true,true,true]),
  ([true,true,true,false,false],[false,true,false,false,true]),
  ([true,true,false,false,true,true,true],[false,true,false,false,true,true,false]),
  ([false,true,false,false,true,true,false,false,true],[true,true,false,false,true,true,false,false]),
  ([false,false,true,true,false,false,true,true,false,false],[true,false,false,true,true,false,false,true]),
  ([true,true,false,false,true,true,false,false,true,true],[false,true,true,false,false,true,true,false]),
  ([true,false,false,true,true,false,false,true,true,false],[false,true,true,false,false,true,true,false,false,true])]

theorem all_rules (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    ∀ p ∈ rules, eval a b p.1 = eval a b p.2 := by
  intro p hp
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rule0 a b ha
  · exact rule1 a b hb
  · exact rule2 a b hab
  · exact rule3 a b ha hb hab
  · exact rule4 a b ha hb hab
  · exact rule5 a b ha hb hab
  · exact rule6 a b ha hb hab
  · exact rule7 a b ha hb hab
  · exact rule8 a b ha hb hab
  · exact rule9 a b ha hb hab
  · exact rule10 a b ha hb hab
  · exact rule11 a b ha hb hab
  · exact rule12 a b ha hb hab

def forms : List (List Bool) := [
  [],
  [false],
  [true],
  [false,false],
  [false,true],
  [true,false],
  [true,true],
  [false,false,true],
  [false,true,false],
  [false,true,true],
  [true,false,false],
  [true,true,false],
  [true,true,true],
  [false,false,true,false],
  [false,false,true,true],
  [false,true,false,false],
  [false,true,true,false],
  [false,true,true,true],
  [true,false,false,true],
  [true,true,false,false],
  [true,true,true,false],
  [false,false,true,false,false],
  [false,false,true,true,false],
  [false,false,true,true,true],
  [false,true,false,false,true],
  [false,true,true,false,false],
  [false,true,true,true,false],
  [true,false,false,true,true],
  [true,true,false,false,true],
  [false,false,true,false,false,true],
  [false,false,true,true,false,false],
  [false,false,true,true,true,false],
  [false,true,false,false,true,true],
  [false,true,true,false,false,true],
  [true,false,false,true,true,false],
  [true,false,false,true,true,true],
  [true,true,false,false,true,true],
  [false,false,true,false,false,true,true],
  [false,false,true,true,false,false,true],
  [false,true,false,false,true,true,false],
  [false,true,false,false,true,true,true],
  [false,true,true,false,false,true,true],
  [true,false,false,true,true,false,false],
  [true,false,false,true,true,true,false],
  [true,true,false,false,true,true,false],
  [false,false,true,false,false,true,true,false],
  [false,false,true,false,false,true,true,true],
  [false,false,true,true,false,false,true,true],
  [false,true,false,false,true,true,false,false],
  [false,true,false,false,true,true,true,false],
  [false,true,true,false,false,true,true,false],
  [true,false,false,true,true,false,false,true],
  [true,true,false,false,true,true,false,false],
  [false,false,true,false,false,true,true,false,false],
  [false,false,true,false,false,true,true,true,false],
  [false,false,true,true,false,false,true,true,false],
  [false,true,true,false,false,true,true,false,false],
  [true,false,false,true,true,false,false,true,true],
  [true,true,false,false,true,true,false,false,true],
  [false,true,true,false,false,true,true,false,false,true]]

/-- Replace the first matching occurrence of one rule, if any. -/
def replace (l r : List Bool) : List Bool → List Bool
  | [] => []
  | x::xs => if l.isPrefixOf (x::xs) then r ++ (x::xs).drop l.length else x :: replace l r xs

theorem replace_sound (a b : G) (l r : List Bool)
    (h : eval a b l = eval a b r) (w : List Bool) :
    eval a b (replace l r w) = eval a b w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [replace]
    split
    · rename_i hp
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp (show l.isPrefixOf (x::xs) = true from hp)
      have hd : (x::xs).drop l.length = t := by rw [← ht]; simp
      rw [hd, ← ht, eval_append, eval_append, h]
    · change eval a b ([x] ++ replace l r xs) = eval a b ([x] ++ xs)
      rw [eval_append, eval_append, ih]

def pass : List (List Bool × List Bool) → List Bool → List Bool
  | [], w => w
  | (l,r)::rs, w => pass rs (replace l r w)

theorem pass_sound (a b : G) (rs : List (List Bool × List Bool))
    (h : ∀ p ∈ rs, eval a b p.1 = eval a b p.2) (w : List Bool) :
    eval a b (pass rs w) = eval a b w := by
  induction rs generalizing w with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨l,r⟩
    change eval a b (pass rs (replace l r w)) = _
    rw [ih (fun p hp => h p (by simp [hp])), replace_sound a b l r (h (l,r) (by simp))]

def reduce : Nat → List Bool → List Bool
  | 0, w => w
  | n+1, w => reduce n (pass rules w)

theorem reduce_sound (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1)
    (n : Nat) (w : List Bool) : eval a b (reduce n w) = eval a b w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [reduce, ih, pass_sound a b rules (all_rules a b ha hb hab)]

theorem tested_transitions :
    forms.all (fun w => ([false,true] : List Bool).all (fun b =>
      forms.contains (reduce 12 (w++[b])))) = true := by decide +kernel

theorem exists_form (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1)
    (w : List Bool) : ∃ v ∈ forms, eval a b v = eval a b w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by decide, rfl⟩
  | append_singleton w t ih =>
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨reduce 12 (v++[t]), ?_, ?_⟩
    · have h := List.all_eq_true.mp (List.all_eq_true.mp tested_transitions v hv) t (by cases t <;> simp)
      simpa only [List.contains_iff_mem] using h
    · rw [reduce_sound a b ha hb hab, eval_append, eval_append, ev]

def invWord : List Bool → List Bool
  | [] => []
  | t::v => invWord v ++ (if t then [true,true,true,true] else [false,false])

theorem eval_invWord (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (w : List Bool) :
    eval a b (invWord w) = (eval a b w)⁻¹ := by
  have ha' : a*a = a⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa [pow_succ, mul_assoc] using ha
  have hb' : b*(b*(b*b)) = b⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa [pow_succ, mul_assoc] using hb
  induction w with
  | nil => simp [invWord,eval]
  | cons t v ih =>
    change eval a b (invWord v ++ _) = (eval a b ([t]++v))⁻¹
    rw [eval_append, ih, eval_append, mul_inv_rev]
    cases t <;> simp [eval, ha', hb']

theorem closure_has_form (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1)
    {x : G} (hx : x ∈ Subgroup.closure ({a,b} : Set G)) : ∃ v ∈ forms, eval a b v = x := by
  have he : ∃ w, eval a b w = x := by
    induction hx using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl|rfl
      · exact ⟨[false], by simp [eval]⟩
      · exact ⟨[true], by simp [eval]⟩
    | one => exact ⟨[],rfl⟩
    | mul g h _ _ ig ih =>
      obtain ⟨u,rfl⟩ := ig
      obtain ⟨v,rfl⟩ := ih
      exact ⟨u++v,eval_append a b u v⟩
    | inv g _ ig =>
      obtain ⟨u,rfl⟩ := ig
      exact ⟨invWord u,eval_invWord a b ha hb u⟩
  obtain ⟨w,rfl⟩ := he
  exact exists_form a b ha hb hab w

theorem eval_mem (a b : G) (w : List Bool) :
    eval a b w ∈ Subgroup.closure ({a,b} : Set G) := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons t w ih =>
    change (if t then b else a) * eval a b w ∈ _
    apply Subgroup.mul_mem _ _ ih
    apply Subgroup.subset_closure
    cases t <;> simp

/-- A kernel-checked bound for the (2,3,5) presentation. The proof only
needs the 120 verified transitions, not an assumption about the size
or correctness of a Todd–Coxeter search. -/
theorem card_closure_le_sixty (a b : G) (ha : a^3 = 1) (hb : b^5 = 1) (hab : (a*b)^2 = 1) :
    Nat.card (Subgroup.closure ({a,b} : Set G)) ≤ 60 := by
  let source := forms.toFinset
  let p (w : source) : Subgroup.closure ({a,b} : Set G) :=
    ⟨eval a b w.val, eval_mem a b w.val⟩
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨w, hw, he⟩ := closure_has_form a b ha hb hab y.property
    exact ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext he⟩
  have bound := Nat.card_le_card_of_surjective p hs
  rw [Nat.card_eq_fintype_card (α := ↥source), Fintype.card_coe] at bound
  exact bound.trans (by decide : source.card ≤ 60)

end Lucchini.Triangle235
