module

public import Lucchini.Research.CrownF4Encoding
public import Lucchini.Research.LabelledCayleyReplay

@[expose] public section

namespace Lucchini.CrownF4

open LabelledCayleyReplay

/-- Extract one little-endian base-four digit. -/
def digit (v i : Nat) : Nat := v / 4^i % 4

theorem digit_pack4 (a b c d : F) :
    digit (pack4 a b c d) 0 = (encode a).val ∧
    digit (pack4 a b c d) 1 = (encode b).val ∧
    digit (pack4 a b c d) 2 = (encode c).val ∧
    digit (pack4 a b c d) 3 = (encode d).val := by
  have ha := (encode a).isLt
  have hb := (encode b).isLt
  have hc := (encode c).isLt
  have hd := (encode d).isLt
  unfold digit pack4
  simp only [pow_zero, Nat.div_one, Nat.reducePow]
  omega

def packNat (a b c d : Nat) : Nat := a + 4*b + 16*c + 64*d

def dot (a b c d : Nat) : Nat := certificateMul a c ^^^ certificateMul b d

/-- Multiply two sparse certificate keys, with column order for the first
byte and row order for the second byte. -/
def mulKey (p q : Nat × Nat) : Nat × Nat :=
  let (x,h) := p
  let (y,k) := q
  let a := digit h 0
  let b := digit h 1
  let c := digit h 2
  let d := digit h 3
  (packNat (digit x 0 ^^^ dot a b (digit y 0) (digit y 1))
           (digit x 1 ^^^ dot c d (digit y 0) (digit y 1))
           (digit x 2 ^^^ dot a b (digit y 2) (digit y 3))
           (digit x 3 ^^^ dot c d (digit y 2) (digit y 3)),
   packNat (dot a b (digit k 0) (digit k 2))
           (dot a b (digit k 1) (digit k 3))
           (dot c d (digit k 0) (digit k 2))
           (dot c d (digit k 1) (digit k 3)))

def colKey (A : Mat) : Nat := pack4 (A 0 0) (A 1 0) (A 0 1) (A 1 1)
def rowKey (A : Mat) : Nat := pack4 (A 0 0) (A 0 1) (A 1 0) (A 1 1)

theorem crownKey_mat (x : Q) :
    crownKey x = (colKey (columnsMatrix x.left.toAdd), rowKey (x.right : Mat)) := rfl

private theorem key_action (X Y H K : Mat) :
    mulKey (colKey X, rowKey H) (colKey Y, rowKey K) =
      (colKey (X + H*Y), rowKey (H*K)) := by
  obtain ⟨x0,x1,x2,x3⟩ := digit_pack4 (X 0 0) (X 1 0) (X 0 1) (X 1 1)
  obtain ⟨y0,y1,y2,y3⟩ := digit_pack4 (Y 0 0) (Y 1 0) (Y 0 1) (Y 1 1)
  obtain ⟨h0,h1,h2,h3⟩ := digit_pack4 (H 0 0) (H 0 1) (H 1 0) (H 1 1)
  obtain ⟨k0,k1,k2,k3⟩ := digit_pack4 (K 0 0) (K 0 1) (K 1 0) (K 1 1)
  simp only [mulKey, colKey, rowKey, x0,x1,x2,x3,y0,y1,y2,y3,h0,h1,h2,h3,k0,k1,k2,k3]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, packNat, pack4, dot, encode_add,
    encode_mul]

theorem mulKey_spec (x y : Q) : mulKey (crownKey x) (crownKey y) = crownKey (x*y) := by
  rw [crownKey_mat x, crownKey_mat y, crownKey_mat (x*y), crown_translation_mul, key_action]
  rfl

def codeMark (i : Letter (Fin 3)) : Nat × Nat :=
  if i.2 then ![(65,65),(0,21),(0,22)] i.1 else ![(65,65),(0,84),(0,148)] i.1

theorem codeMark_spec (i : Letter (Fin 3)) : codeMark i = crownKey (signed marks i) := by
  rcases i with ⟨j,b⟩
  cases b <;> fin_cases j <;> decide

def stepKey (p : Nat × Nat) (i : Letter (Fin 3)) : Nat × Nat := mulKey p (codeMark i)

theorem stepKey_spec (q : Q) (i : Letter (Fin 3)) :
    stepKey (crownKey q) i = crownKey (q * signed marks i) := by
  rw [stepKey, codeMark_spec, mulKey_spec]

theorem identity_key : crownKey (1 : Q) = (0,65) := by decide

def fourthKey (p : Nat × Nat) : Nat × Nat :=
  let s := mulKey p p
  mulKey s s

theorem fourthKey_spec (q : Q) : fourthKey (crownKey q) = crownKey (q^4) := by
  rw [fourthKey, mulKey_spec, mulKey_spec]
  congr 1
  simp [pow_succ, mul_assoc]

def detKey (t : Nat) : Nat := dot (digit t 0) (digit t 1) (digit t 3) (digit t 2)

theorem detKey_colKey (a b c d : F) :
    detKey (pack4 a b c d) = (encode (a*d - b*c)).val := by
  obtain ⟨a0,a1,a2,a3⟩ := digit_pack4 a b c d
  have hneg : ∀ x : F, -x = x := by decide
  rw [detKey, a0, a1, a2, a3, sub_eq_add_neg, hneg, encode_add, encode_mul, encode_mul]
  rfl

def goodKey (p : Nat × Nat) : Bool := p.2 == 65 && !(detKey p.1 == 0)

theorem goodKey_spec (q : Q) : goodKey (crownKey q) = true ↔ good q := by
  have hright : (crownKey q).2 = 65 ↔ q.right = 1 := by
    have ho : (crownKey (⟨q.left, 1⟩ : Q)).2 = 65 := by
      change rowKey ((1 : H) : Mat) = 65
      decide
    constructor
    · intro h
      have hk : crownKey q = crownKey (⟨q.left, 1⟩ : Q) :=
        Prod.ext rfl (h.trans ho.symm)
      exact congrArg SemidirectProduct.right (crownKey_injective hk)
    · intro h
      rw [← ho]
      exact congrArg (fun k : H => rowKey (k : Mat)) h
  have hd : detKey (crownKey q).1 =
      (encode (q.left.toAdd.1 0 * q.left.toAdd.2 1 -
        q.left.toAdd.1 1 * q.left.toAdd.2 0)).val :=
    detKey_colKey _ _ _ _
  have hz (t : F) : (encode t).val = 0 ↔ t = 0 := by
    constructor
    · intro h
      exact encoding.injective (Fin.ext h)
    · rintro rfl
      rfl
  simp [goodKey, good, hright, hd, hz]

def badKey (p : Nat × Nat) : Bool := (fourthKey p == (0,65)) && !(goodKey p)

theorem badKey_spec (q : Q) :
    badKey (crownKey q) = true ↔ q^4 = 1 ∧ ¬ good q := by
  rw [badKey, fourthKey_spec, ← identity_key]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  exact and_congr (crownKey_injective.eq_iff) (not_congr (goodKey_spec q))

end Lucchini.CrownF4
