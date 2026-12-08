module

public import Lucchini.Research.CrownF4PackedWalk
public import Lucchini.Research.CrownG0Packing
public import Lucchini.Research.WreathLeftCoordinate

@[expose] public section

namespace Lucchini.G0CertificateEval

open CrownF4 CrownG0Packing WreathLeftCoordinate
open LabelledCayleyReplay (Letter signed)

abbrev Key := Nat × Nat
abbrev Word := List (Letter (Fin 3))

def pack (a z : Nat) : Nat := a + 8*z

def unpackLabel (B : Nat → Nat → Nat) (h : checkTable B = true) (n : Nat) :
    Kernel B h := unpack B h (n % 8) (n / 8)

theorem unpackLabel_pack (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a z : Nat) (ha : a < 8) :
    unpackLabel B h (pack a z) = unpack B h a z := by
  have hm : pack a z % 8 = a := by unfold pack; omega
  have hd : pack a z / 8 = z := by unfold pack; omega
  simp only [unpackLabel, hm, hd]

def mulLabel (B : Nat → Nat → Nat) (a b : Nat) : Nat :=
  pack (a%8 ^^^ b%8) (a/8 ^^^ b/8 ^^^ B (a%8) (b%8))

def invLabel (B : Nat → Nat → Nat) (a : Nat) : Nat :=
  pack (a%8) (a/8 ^^^ B (a%8) (a%8))

theorem unpackLabel_mul (B : Nat → Nat → Nat) (h : checkTable B = true) (a b : Nat) :
    unpackLabel B h (mulLabel B a b) = unpackLabel B h a * unpackLabel B h b := by
  have ha : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt _ (by decide)
  have hx : a % 8 ^^^ b % 8 < 8 := Nat.xor_lt_two_pow (n := 3) ha hb
  unfold mulLabel
  rw [unpackLabel_pack B h _ _ hx]
  exact (unpack_mul B h _ _ _ _ ha hb).symm

theorem unpackLabel_inv (B : Nat → Nat → Nat) (h : checkTable B = true) (a : Nat) :
    unpackLabel B h (invLabel B a) = (unpackLabel B h a)⁻¹ := by
  have ha : a % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold invLabel
  rw [unpackLabel_pack B h _ _ ha]
  exact (unpack_inv B h _ _ ha).symm

@[simp] theorem unpackLabel_zero (B : Nat → Nat → Nat) (h : checkTable B = true) :
    unpackLabel B h 0 = 1 := unpack_zero B h

def lift (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (i : Fin 3) :
    LabelledWreath Q (Kernel B h) :=
  ofLeft (marks i) (fun v => unpackLabel B h (label i (crownKey v)))

def eval (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (w : Word) :
    LabelledWreath Q (Kernel B h) :=
  (w.map (signed (lift B h label))).prod

/-- Recursion starts with the rightmost letter. The first output is the
translated vertex and the second is the packed value there. -/
def walk (B : Nat → Nat → Nat) (label : Fin 3 → Key → Nat)
    (v : Key) : Word → Key × Nat
  | [] => (v, 0)
  | i :: w =>
    let (atRest, rest) := walk B label v w
    let next := mulKey (codeMark i) atRest
    let coeff := if i.2 then invLabel B (label i.1 next) else label i.1 atRest
    (next, mulLabel B coeff rest)

theorem toLeft_one (v : Q) (B : Nat → Nat → Nat) (h : checkTable B = true) :
    toLeft (1 : LabelledWreath Q (Kernel B h)) v = 1 := rfl

theorem toLeft_inv {B : Nat → Nat → Nat} {h : checkTable B = true} (w : LabelledWreath Q (Kernel B h)) (v : Q) :
    toLeft w⁻¹ v = (toLeft w (w.right⁻¹ * v))⁻¹ := by
  unfold toLeft
  rw [labelledWreath_inv_left]
  simp only [SemidirectProduct.inv_right, inv_inv, mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]

theorem signed_right (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (i : Letter (Fin 3)) :
    (signed (lift B h label) i).right = signed marks i := by
  rcases i with ⟨i, b⟩
  cases b <;> rfl

theorem signed_left (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (i : Letter (Fin 3)) (v : Q) :
    toLeft (signed (lift B h label) i) v =
      if i.2 then
        (unpackLabel B h (label i.1 (crownKey (signed marks i * v))))⁻¹
      else unpackLabel B h (label i.1 (crownKey v)) := by
  rcases i with ⟨i, b⟩
  cases b
  · change toLeft (lift B h label i) v = _
    unfold lift
    rw [toLeft_ofLeft]
    rfl
  · change toLeft (lift B h label i)⁻¹ v =
      (unpackLabel B h (label i (crownKey ((marks i)⁻¹ * v))))⁻¹
    rw [toLeft_inv]
    unfold lift
    rw [ofLeft_right, toLeft_ofLeft]

theorem eval_cons (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (i : Letter (Fin 3)) (w : Word) :
    eval B h label (i::w) = signed (lift B h label) i * eval B h label w := rfl

theorem walk_spec (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (v : Q) (w : Word) :
    (walk B label (crownKey v) w).1 = crownKey ((eval B h label w).right * v) ∧
    unpackLabel B h (walk B label (crownKey v) w).2 =
      toLeft (eval B h label w) v := by
  induction w with
  | nil =>
    simp [walk, eval, toLeft_one]
  | cons i w ih =>
    obtain ⟨hv, hl⟩ := ih
    constructor
    · simp only [walk, hv, codeMark_spec, mulKey_spec, eval_cons]
      rw [SemidirectProduct.mul_right, signed_right, mul_assoc]
    · simp only [walk, hv, unpackLabel_mul, hl, eval_cons, toLeft_mul, signed_left,
        codeMark_spec, mulKey_spec]
      cases i.2 <;> simp [unpackLabel_inv]

theorem eval_right_of_check (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (w : Word) (q : Q)
    (check : (walk B label (0,65) w).1 = crownKey q) :
    (eval B h label w).right = q := by
  apply crownKey_injective
  have eq := (walk_spec B h label 1 w).1
  rw [mul_one, identity_key, check] at eq
  exact eq.symm

theorem eq_of_left_checks {B : Nat → Nat → Nat} {h : checkTable B = true} (a b : LabelledWreath Q (Kernel B h))
    (hr : a.right = b.right) (hl : ∀ v : Q, toLeft a v = toLeft b v) : a = b := by
  rw [← ofLeft_toLeft a, ← ofLeft_toLeft b, hr, funext hl]


/-- The complement matrix keys of the finite crown, in the certificate's order. -/
def rowKeys : List Nat :=
  [65, 20, 84, 148, 212, 56, 120, 184, 248, 44, 108, 172, 236, 81, 97, 113, 69, 21, 229, 181, 73, 217, 169, 57, 77, 157, 45, 253, 194, 210, 226, 242, 198, 22, 166, 118, 202, 154, 106, 58, 206, 94, 46, 190, 131, 147, 163, 179, 135, 23, 103, 247, 139, 91, 235, 59, 143, 223, 47, 127]

theorem key_byte (q : Q) : (crownKey q).1 < 256 := by
  let v := q.left.toAdd
  have h0 := (encode (v.1 0)).isLt
  have h1 := (encode (v.1 1)).isLt
  have h2 := (encode (v.2 0)).isLt
  have h3 := (encode (v.2 1)).isLt
  change pack4 (v.1 0) (v.1 1) (v.2 0) (v.2 1) < 256
  unfold pack4
  omega

set_option maxHeartbeats 3000000 in
theorem key_row (q : Q) : (crownKey q).2 ∈ rowKeys := by
  let r := slRawEquiv q.right
  exact (by decide +kernel : ∀ p : Raw, rawDet p = 1 →
      pack4 p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ rowKeys) r.val r.property

def checkRow (p : Key → Bool) (r : Nat) : Bool :=
  (List.range 256).all (fun x => p (x,r))

theorem checkRows_sound (p : Key → Bool) (hp : ∀ r ∈ rowKeys, checkRow p r = true)
    (q : Q) : p (crownKey q) = true :=
  List.all_eq_true.mp (hp _ (key_row q)) _ (List.mem_range.mpr (key_byte q))

theorem eq_of_packed_word_checks (B : Nat → Nat → Nat) (h : checkTable B = true)
    (label : Fin 3 → Key → Nat) (w : Word)
    (q : Q) (data : Key → Nat)
    (hend : (walk B label (0,65) w).1 = crownKey q)
    (hrows : ∀ r ∈ rowKeys, checkRow (fun p => (walk B label p w).2 == data p) r = true) :
    eval B h label w = ofLeft q (fun v => unpackLabel B h (data (crownKey v))) := by
  apply eq_of_left_checks
  · exact eval_right_of_check B h label w q hend
  · intro v
    rw [toLeft_ofLeft, ← (walk_spec B h label v w).2]
    exact congrArg (unpackLabel B h) (beq_iff_eq.mp (checkRows_sound _ hrows v))

/-- Left-labelled product with a general base label in the fiber of `q`. -/
def powLabel (B : Nat → Nat → Nat) (q : Key) (label : Key → Nat) (v : Key) :
    Nat → Nat
  | 0 => 0
  | n+1 => mulLabel B (powLabel B q label (mulKey q v) n) (label v)

theorem powLabel_spec (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a : LabelledWreath Q (Kernel B h)) (label : Key → Nat)
    (hl : ∀ v : Q, unpackLabel B h (label (crownKey v)) = toLeft a v)
    (v : Q) (n : Nat) :
    unpackLabel B h (powLabel B (crownKey a.right) label (crownKey v) n) =
      toLeft (a^n) v := by
  induction n generalizing v with
  | zero => rw [powLabel, unpackLabel_zero, pow_zero, toLeft_one]
  | succ n ih =>
    rw [powLabel, mulKey_spec, unpackLabel_mul, ih, hl, pow_succ, toLeft_mul]

theorem pow_eq_one_of_packed_checks (B : Nat → Nat → Nat) (h : checkTable B = true)
    (a : LabelledWreath Q (Kernel B h)) (label : Key → Nat)
    (hl : ∀ v : Q, unpackLabel B h (label (crownKey v)) = toLeft a v)
    (n : Nat) (hq : a.right^n = 1)
    (hrows : ∀ r ∈ rowKeys,
      checkRow (fun p => powLabel B (crownKey a.right) label p n == 0) r = true) :
    a^n = 1 := by
  apply eq_of_left_checks
  · change SemidirectProduct.rightHom (a^n) = SemidirectProduct.rightHom (1 : LabelledWreath Q (Kernel B h))
    rw [map_pow, map_one]
    exact hq
  · intro v
    rw [← powLabel_spec B h a label hl, toLeft_one]
    have hp := beq_iff_eq.mp (checkRows_sound _ hrows v)
    rw [hp, unpackLabel_zero]

end Lucchini.G0CertificateEval
