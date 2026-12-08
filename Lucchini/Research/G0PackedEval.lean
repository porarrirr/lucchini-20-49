module

public import Lucchini.Research.G0CrownWarpSound
public import Lucchini.Research.G0Endpoint

@[expose] public section

namespace Lucchini.G0PackedEval

open CrownF4 WreathLeftCoordinate G0CertificateEval G0CertificateChecks G0CertificateLanes
open G0RowArithmetic
open LabelledCayleyReplay (Letter signed)
open ActualG0Data (B table_ok K W liftPacked liftField valid_liftPacked fromPacked)

theorem cocycle_checked :
    ∀ a b c d e f : Bool, B (bits a b c) (bits d e f) =
      (mask ((b && e) ^^ (c && d)) &&& G0FixedDirection.markedDirection) := by
  decide +kernel

def shiftRow (m : Fin 26) (r : Row) : Row :=
  ⟨G0CrownWarp.shift m r.a, G0CrownWarp.shift m r.b,
   G0CrownWarp.shift m r.c, G0CrownWarp.shift m r.z⟩

theorem shift_valid (m : Fin 26) (r : Row) (p : Key) (h : p.1 < 256)
    (hv : valid r (G0Moves.move m p).1) : valid (shiftRow m r) p.1 := by
  simpa only [valid, shiftRow, G0CrownWarp.field_shift m _ p h] using hv

theorem shift_label (m : Fin 26) (r : Row) (p : Key) (h : p.1 < 256) :
    label (shiftRow m r) p.1 = label r (G0Moves.move m p).1 := by
  simp only [label, parity, shiftRow, G0CrownWarp.field_shift m _ p h]

def rowMove (m : Fin 26) (r : Nat) : Nat := G0Moves.byte (G0Moves.matrix m) r

theorem rowMove_eq (m : Fin 26) (p : Key) : rowMove m p.2 = (G0Moves.move m p).2 := rfl

theorem crownMove (m : Fin 26) (g q : Q) (hm : G0Moves.key m = crownKey g) :
    G0Moves.move m (crownKey q) = crownKey (g*q) := by
  rw [G0Moves.move_eq _ _ (key_byte q) (row_small (crownKey q).2 (key_row q)), hm, mulKey_spec]
where
  row_small (r : Nat) (hr : r ∈ rowKeys) : r < 256 :=
    (by decide +kernel : ∀ j ∈ rowKeys, j < 256) r hr

def liftIndex (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3, Nat.mod_lt _ (by decide)⟩

def signedRow (i : Letter (Fin 3)) (r : Nat) : Row :=
  if i.2 then
    inv (shiftRow (G0Moves.index i) (liftPacked (liftIndex i.1) (rowMove (G0Moves.index i) r)))
  else liftPacked (liftIndex i.1) r

theorem signedRow_ok (i : Letter (Fin 3)) (q : Q) :
    let p := crownKey q
    let r := signedRow i p.2
    valid r p.1 ∧ fromPacked (label r p.1) = toLeft (signed (G0CertificateEval.lift B table_ok inLabel) i) q := by
  let m := G0Moves.index i
  have hg : G0Moves.key m = crownKey (signed marks i) :=
    (G0Moves.index_spec i).trans (codeMark_spec i)
  have hx := crownMove m (signed marks i) q hg
  have hi := key_byte q
  have ht : rowMove m (crownKey q).2 = (crownKey (signed marks i*q)).2 :=
    (rowMove_eq m (crownKey q)).trans (congrArg Prod.snd hx)
  change valid (signedRow i (crownKey q).2) (crownKey q).1 ∧ _
  rw [signed_left]
  unfold signedRow
  split
  · have hv := shift_valid m _ (crownKey q) hi
      (valid_liftPacked (liftIndex i.1) (rowMove m (crownKey q).2) _ (G0Moves.move_small m _).1)
    refine ⟨valid_inv hv, ?_⟩
    rw [label_inv B cocycle_checked hi hv, shift_label m _ (crownKey q) hi, hx, ht]
    exact unpackLabel_inv B table_ok _
  · exact ⟨valid_liftPacked _ _ _ hi,rfl⟩

def wordRowRev (r : Nat) : Word → Row
  | [] => zero
  | i::w => mul
      (shiftRow (G0Moves.index i) (wordRowRev (rowMove (G0Moves.index i) r) w))
      (signedRow i r)

def wordRow (r : Nat) (w : Word) : Row := wordRowRev r w.reverse

theorem wordRowRev_ok (w : Word) (q : Q) :
    let p := crownKey q
    let r := wordRowRev p.2 w
    valid r p.1 ∧ fromPacked (label r p.1) = toLeft (evalWord w.reverse) q := by
  induction w generalizing q with
  | nil =>
    exact ⟨valid_zero _, by rw [wordRowRev, label_zero]; exact unpackLabel_zero B table_ok⟩
  | cons i w ih =>
    let m := G0Moves.index i
    let g := signed marks i
    let p := crownKey q
    have hm : G0Moves.key m = crownKey g := (G0Moves.index_spec i).trans (codeMark_spec i)
    have hv := crownMove m g q hm
    have hr : rowMove m p.2 = (crownKey (g*q)).2 :=
      (rowMove_eq m p).trans (congrArg Prod.snd hv)
    have hq := key_byte q
    have hs := signedRow_ok i q
    have hi := ih (g*q)
    have hShift : valid (shiftRow m (wordRowRev (rowMove m p.2) w)) p.1 := by
      apply shift_valid m _ p hq
      rw [hr,hv]
      exact hi.1
    change valid (mul _ _) p.1 ∧ _
    refine ⟨valid_mul hShift hs.1, ?_⟩
    change fromPacked (label (mul _ _) p.1) = _
    rw [label_mul B cocycle_checked hq hShift hs.1, shift_label m _ p hq, hr, hv]
    change unpackLabel B table_ok (mulLabel B _ _) = _
    rw [unpackLabel_mul]
    change fromPacked _ * fromPacked _ = _
    rw [hi.2, hs.2]
    have hEval : evalWord (i::w).reverse =
        evalWord w.reverse * signed (G0CertificateEval.lift B table_ok inLabel) i := by
      simp [evalWord, G0CertificateEval.eval]
    rw [hEval,toLeft_mul,signed_right]

theorem wordRow_ok (w : Word) (q : Q) :
    valid (wordRow (crownKey q).2 w) (crownKey q).1 ∧
      fromPacked (label (wordRow (crownKey q).2 w) (crownKey q).1) = toLeft (evalWord w) q := by
  simpa only [wordRow, List.reverse_reverse] using wordRowRev_ok w.reverse q

end Lucchini.G0PackedEval
