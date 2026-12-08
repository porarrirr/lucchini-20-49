module

public import Lucchini.Research.G0PackedEval
public import Lucchini.Research.G0PackedNormalizer

@[expose] public section

namespace Lucchini.G0PackedObligations

open G0PackedEval G0RowArithmetic G0CertificateLanes
open G0CertificateEval G0CertificateChecks G0CertificateWords
open ActualG0Data (B table_ok K W basePacked baseField liftPacked valid_liftPacked liftField baseHom fromPacked phiField
  coordNorm toLeft_baseHom centerAt centerCols)
open CrownF4 (Q crownKey mulKey mulKey_spec)
open G0FixedDirection (repeat35)
open PackedBinaryRows
open WreathLeftCoordinate

def highRow (v r : Nat) : Nat :=
  let data := fun i : Fin 38 => basePacked (ActualG0Data.rowIndex r) i
  combine (v/8) (List.ofFn fun j : Fin 35 => data ⟨j.val+3, by omega⟩) ^^^
  combine (v%8) (List.ofFn fun j : Fin 3 => data ⟨j.val, by omega⟩)

def baseRow (v r : Nat) : Row :=
  ⟨repeat35 (mask (v.testBit 0)) 256,
   repeat35 (mask (v.testBit 1)) 256,
   repeat35 (mask (v.testBit 2)) 256,
   highRow v r⟩

private theorem low_bits (v : Nat) :
    bits (v.testBit 0) (v.testBit 1) (v.testBit 2) = v % 8 := by
  have hh (i : Fin 8) : bits (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) = i.val :=
    (by decide : ∀ i : Fin 8, bits (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) = i.val) i
  have he := hh ⟨v % 2^3,Nat.mod_lt _ (by decide)⟩
  change bits (v.testBit 0) (v.testBit 1) (v.testBit 2) = v % 2^3
  simpa only [Nat.testBit_mod_two_pow, (by decide : 0 < (3 : Nat)), (by decide : 1 < (3 : Nat)),
    (by decide : 2 < (3 : Nat)), decide_true, Bool.true_and] using he

theorem baseRow_ok (v : Nat) (p : Key) (h : p.1 < 256) :
    valid (baseRow v p.2) p.1 ∧ label (baseRow v p.2) p.1 = phiField v p := by
  have hm (b : Bool) : mask b < 2^35 := by cases b <;> decide
  have hmask (b : Bool) : field 35 (repeat35 (mask b) 256) p.1 = mask b :=
    G0FixedDirection.field35_repeat _ _ _ (hm b) h
  refine ⟨⟨v.testBit 0,v.testBit 1,v.testBit 2,hmask _,hmask _,hmask _⟩,?_⟩
  simp only [label, parity, baseRow, hmask, mask_ne_zero, low_bits, pack, highRow,
    phiField, field_xor]
  change _ + 8 * (G0FixedDirection.field35 (combine _ _) p.1 ^^^
    G0FixedDirection.field35 (combine _ _) p.1) = _
  simp only [G0PackedNormalizer.field35_combine, List.map_ofFn, Function.comp_def]
  rfl

def normalIndex (i : Fin 3) : Fin 26 := ⟨(i.val+1)%3, by omega⟩

def normalRow (i : Fin 3) (v w r : Nat) : Prop :=
  mul (liftPacked i r) (baseRow v r) =
    mul (shiftRow (normalIndex i) (baseRow w (rowMove (normalIndex i) r)))
      (liftPacked i r)

instance (i : Fin 3) (v w r : Nat) : Decidable (normalRow i v w r) := by
  unfold normalRow
  infer_instance

theorem normalRow_sound (i : Fin 3) (v w : Nat) (q : Q)
    (h : normalRow i v w (crownKey q).2) :
    ActualG0Data.checkMove i v w (crownKey q) = true := by
  let m := normalIndex i
  let p := crownKey q
  have hm : G0Moves.key m = ActualG0Data.markKey i := by
    change G0Moves.key (normalIndex i) = ActualG0Data.markKey i
    fin_cases i <;> decide
  have hx := crownMove m (ActualG0Data.endpoints i) q (hm.trans (ActualG0Data.markKey_spec i))
  have hv := key_byte q
  have hs := G0Moves.move_small m p
  have hshift : valid (shiftRow m (baseRow w (rowMove m p.2))) p.1 :=
    shift_valid m _ p hv (baseRow_ok w (G0Moves.move m p) hs.1).1
  have hh := congrArg (fun u => label u p.1) h
  change label (mul (liftPacked i p.2) (baseRow v p.2)) p.1 =
    label (mul (shiftRow m (baseRow w (rowMove m p.2))) (liftPacked i p.2)) p.1 at hh
  rw [label_mul B cocycle_checked hv (valid_liftPacked i _ _ hv) (baseRow_ok v p hv).1,
    label_mul B cocycle_checked hv hshift (valid_liftPacked i _ _ hv),
    shift_label m _ p hv, (baseRow_ok v p hv).2] at hh
  change mulLabel B (liftField i p) (phiField v p) =
    mulLabel B (label (baseRow w (G0Moves.move m p).2) (G0Moves.move m p).1) (liftField i p) at hh
  rw [(baseRow_ok w _ hs.1).2, hx, ← mulKey_spec, ← ActualG0Data.markKey_spec] at hh
  exact beq_iff_eq.mpr hh

def relRow (w : Word) (v r : Nat) : Prop := wordRow r w = baseRow v r

instance (w : Word) (v r : Nat) : Decidable (relRow w v r) := by
  unfold relRow
  infer_instance

theorem relRow_sound (w : Word) (v : Nat)
    (hr : (walk B inLabel (0,65) w).1 = (0,65))
    (hh : ∀ r ∈ rowKeys, relRow w v r) :
    evalWord w = baseHom (fromPacked v) := by
  apply eq_of_left_checks
  · exact eval_right_of_check B table_ok inLabel w 1 (hr.trans CrownF4.identity_key.symm)
  · intro q
    rw [← (wordRow_ok w q).2, toLeft_baseHom]
    rw [show wordRow (crownKey q).2 w = baseRow v (crownKey q).2 from hh _ (key_row q)]
    rw [(baseRow_ok v _ (key_byte q)).2]

def badIndex (i : Fin 21) : Fin 26 := ⟨i.val+5, by omega⟩

theorem badIndex_key (i : Fin 21) :
    G0Moves.key (badIndex i) = crownKey (G0BadClasses.badReps i) := by
  rw [G0BadClasses.badReps_key]
  fin_cases i <;> decide +kernel

def fiberRow (m : Fin 26) (w : Word) (c r : Nat) : Row :=
  mul (shiftRow m (baseRow c (rowMove m r))) (wordRow r w)

theorem fiberRow_ok (i : Fin 21) (w : Word) (c : Nat)
    (hw : (evalWord w).right = G0BadClasses.badReps i) (q : Q) :
    let p := crownKey q
    let r := fiberRow (badIndex i) w c p.2
    valid r p.1 ∧ fromPacked (label r p.1) = toLeft (baseHom (fromPacked c) * evalWord w) q := by
  let m := badIndex i
  let p := crownKey q
  have hx := crownMove m (evalWord w).right q (by rw [hw,badIndex_key])
  have hs := G0Moves.move_small m p
  have hq := key_byte q
  have hsh : valid (shiftRow m (baseRow c (rowMove m p.2))) p.1 :=
    shift_valid m _ p hq (baseRow_ok c (G0Moves.move m p) hs.1).1
  have hWord := wordRow_ok w q
  change valid (mul _ _) p.1 ∧ fromPacked (label (mul _ _) p.1) = _
  refine ⟨valid_mul hsh hWord.1,?_⟩
  rw [label_mul B cocycle_checked hq hsh hWord.1, shift_label m _ p hq]
  change fromPacked (mulLabel B (label (baseRow c (G0Moves.move m p).2) (G0Moves.move m p).1) _) = _
  rw [(baseRow_ok c _ hs.1).2, hx]
  change unpackLabel B table_ok (mulLabel B _ _) = _
  rw [unpackLabel_mul]
  change fromPacked _ * fromPacked _ = _
  rw [hWord.2, toLeft_mul, toLeft_baseHom]

def powerRows (m : Fin 26) (row : Nat → Row) : Nat → Nat → Row
  | 0, _ => zero
  | n+1, r => mul (shiftRow m (powerRows m row n (rowMove m r))) (row r)

theorem powerRows_ok (m : Fin 26) (row : Nat → Row) (g : W)
    (hm : G0Moves.key m = crownKey g.right)
    (hw : ∀ q : Q, valid (row (crownKey q).2) (crownKey q).1 ∧
      fromPacked (label (row (crownKey q).2) (crownKey q).1) = toLeft g q)
    (n : Nat) (q : Q) : let r := powerRows m row n (crownKey q).2
      valid r (crownKey q).1 ∧ fromPacked (label r (crownKey q).1) = toLeft (g^n) q := by
  induction n generalizing q with
  | zero =>
    exact ⟨valid_zero _, by rw [powerRows, label_zero, pow_zero]; exact unpackLabel_zero B table_ok⟩
  | succ n ih =>
    let p := crownKey q
    have hx := crownMove m g.right q hm
    have hrow : rowMove m p.2 = (crownKey (g.right*q)).2 :=
      (rowMove_eq m p).trans (congrArg Prod.snd hx)
    have hq := key_byte q
    have hi := ih (g.right*q)
    have hsh : valid (shiftRow m (powerRows m row n (rowMove m p.2))) p.1 := by
      apply shift_valid m _ p hq
      rw [hrow,hx]
      exact hi.1
    change valid (mul _ _) p.1 ∧ fromPacked (label (mul _ _) p.1) = _
    refine ⟨valid_mul hsh (hw q).1,?_⟩
    rw [label_mul B cocycle_checked hq hsh (hw q).1, shift_label m _ p hq,hrow,hx]
    change unpackLabel B table_ok (mulLabel B _ _) = _
    rw [unpackLabel_mul]
    change fromPacked _ * fromPacked _ = _
    rw [hi.2,(hw q).2,pow_succ,toLeft_mul]

def fourthRow (i : Fin 21) (w : Word) (c r : Nat) : Prop :=
  powerRows (badIndex i) (fiberRow (badIndex i) w c) 4 r = zero

instance (i : Fin 21) (w : Word) (c r : Nat) : Decidable (fourthRow i w c r) := by
  unfold fourthRow
  infer_instance

theorem fourthRow_sound (i : Fin 21) (w : Word) (c : Nat)
    (hw : (evalWord w).right = G0BadClasses.badReps i)
    (h : ∀ r ∈ rowKeys, fourthRow i w c r) :
    (baseHom (fromPacked c) * evalWord w)^4 = 1 := by
  let g := baseHom (fromPacked c) * evalWord w
  have hg : g.right = G0BadClasses.badReps i := (one_mul (evalWord w).right).trans hw
  change g^4 = 1
  apply eq_of_left_checks
  · change SemidirectProduct.rightHom (g^4) = SemidirectProduct.rightHom (1 : W)
    rw [map_pow,map_one]
    exact (congrArg (fun q : Q => q^4) hg).trans (G0BadClasses.badReps_bad i).1
  · intro q
    rw [← (powerRows_ok (badIndex i) _ g (by rw [hg,badIndex_key]) (fiberRow_ok i w c hw) 4 q).2]
    rw [show powerRows (badIndex i) (fiberRow (badIndex i) w c) 4 (crownKey q).2 = zero from h _ (key_row q),
      label_zero]
    exact unpackLabel_zero B table_ok

def normRows (m : Fin 26) (col : Fin 38) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r =>
    let s := rowMove m r
    G0CrownWarp.shift m (normRows m col n s ^^^ basePacked (ActualG0Data.rowIndex s) col)

theorem centerAt_bit (q : Q) (j : Fin 35) : centerAt q (Pi.single j 1) =
    CrownG0Packing.central (centerCols q j) := by
  funext l
  change (∑ k : Fin 35, (Pi.single j (1 : ZMod 2) : CrownG0Packing.Z) k *
    bit ((centerCols q k).testBit l.val)) = bit ((centerCols q j).testBit l.val)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem normRows_ok (m : Fin 26) (g : Q) (hm : G0Moves.key m = crownKey g)
    (j : Fin 35) (n : Nat) (q : Q) :
    CrownG0Packing.central (field 35 (normRows m ⟨j.val+3,by omega⟩ n (crownKey q).2) (crownKey q).1) =
      coordNorm g n q (Pi.single j 1) := by
  induction n generalizing q with
  | zero => simp [normRows,coordNorm,CrownG0Packing.central_zero]
  | succ n ih =>
    let p := crownKey q
    have hx := crownMove m g q hm
    have hr : rowMove m p.2 = (crownKey (g*q)).2 :=
      (rowMove_eq m p).trans (congrArg Prod.snd hx)
    rw [normRows, G0CrownWarp.field_shift m _ p (key_byte q), hr,hx,field_xor,
      CrownG0Packing.central_xor,ih,coordNorm,AddMonoidHom.add_apply,centerAt_bit]
    rfl

def normRowCheck (i : Fin 21) (j : Fin 35) (r : Nat) : Prop :=
  normRows (badIndex i) ⟨j.val+3,by omega⟩ 4 r = 0

instance (i : Fin 21) (j : Fin 35) (r : Nat) : Decidable (normRowCheck i j r) := by
  unfold normRowCheck
  infer_instance

theorem normRow_sound (i : Fin 21) (j : Fin 35) (q : Q)
    (h : normRowCheck i j (crownKey q).2) :
    coordNorm (G0BadClasses.badReps i) 4 q (Pi.single j 1) = 0 := by
  rw [← normRows_ok _ _ (badIndex_key i), show normRows _ _ _ _ = 0 from h, field_zero,
    CrownG0Packing.central_zero]

end Lucchini.G0PackedObligations
