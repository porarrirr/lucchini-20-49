module

public import Lucchini.Research.CrownF4PackedWalk

@[expose] public section

namespace Lucchini.G0BadKeys

open CrownF4

abbrev Key := Nat × Nat

def validKey (p : Key) : Bool :=
  decide (p.1 < 256) && decide (p.2 < 256) && (detKey p.2 == 1)

def unpackDigit (n i : Nat) : F :=
  decode ⟨digit n i, Nat.mod_lt _ (by decide)⟩

theorem encode_unpackDigit (n i : Nat) : (encode (unpackDigit n i)).val = digit n i :=
  congrArg Fin.val (encoding.apply_symm_apply ⟨digit n i, Nat.mod_lt _ (by decide)⟩)

theorem pack4_unpackDigit (n : Nat) (hn : n < 256) :
    pack4 (unpackDigit n 0) (unpackDigit n 1)
      (unpackDigit n 2) (unpackDigit n 3) = n := by
  simp only [pack4, encode_unpackDigit, digit, pow_zero, Nat.div_one, Nat.reducePow]
  omega

theorem pack4_lt (a b c d : F) : pack4 a b c d < 256 := by
  have ha := (encode a).isLt
  have hb := (encode b).isLt
  have hc := (encode c).isLt
  have hd := (encode d).isLt
  unfold pack4
  omega

private theorem encode_det (a b c d : F) :
    detKey (pack4 a b c d) = (encode (rawDet (a,b,c,d))).val := by
  rw [detKey_colKey, rawDet]

theorem valid_crownKey (q : Q) : validKey (crownKey q) = true := by
  have hd : rawDet ((q.right : Mat) 0 0, (q.right : Mat) 0 1,
      (q.right : Mat) 1 0, (q.right : Mat) 1 1) = 1 := by
    rw [← rawMatrix_det]
    have he : rawMatrix ((q.right : Mat) 0 0, (q.right : Mat) 0 1,
        (q.right : Mat) 1 0, (q.right : Mat) 1 1) = (q.right : Mat) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [he]
    exact q.right.property
  simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨pack4_lt _ _ _ _, pack4_lt _ _ _ _⟩, ?_⟩
  change detKey (pack4 _ _ _ _) = 1
  rw [encode_det, hd]
  decide

def ofKey (k : Key) (hk : validKey k = true) : Q :=
  let v := k.1
  let h := k.2
  let r : Raw := (unpackDigit h 0, unpackDigit h 1, unpackDigit h 2, unpackDigit h 3)
  ⟨Multiplicative.ofAdd (![unpackDigit v 0, unpackDigit v 1],
      ![unpackDigit v 2, unpackDigit v 3]),
    ⟨rawMatrix r, by
      simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      rw [rawMatrix_det]
      apply encoding.injective
      apply Fin.ext
      change (encode (rawDet r)).val = 1
      rw [← encode_det, pack4_unpackDigit _ hk.1.2]
      exact hk.2⟩⟩

theorem crownKey_ofKey (k : Key) (hk : validKey k = true) :
    crownKey (ofKey k hk) = k := by
  have hb := hk
  simp only [validKey, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact Prod.ext (pack4_unpackDigit _ hb.1.1) (pack4_unpackDigit _ hb.1.2)

theorem ofKey_crownKey (q : Q) : ofKey (crownKey q) (valid_crownKey q) = q :=
  crownKey_injective (crownKey_ofKey _ _)

/-- A proposed inverse, verified by multiplication where used. -/
def inverseCandidate (k : Key) : Key :=
  let h := k.2
  let u := packNat (digit h 3) (digit h 1) (digit h 2) (digit h 0)
  ((mulKey (0,u) (k.1,65)).1, u)

theorem conjugate_of_key_checks (q r : Q) (c : Key)
    (hc : validKey c = true) (hi : validKey (inverseCandidate c) = true)
    (hm : mulKey c (inverseCandidate c) = (0,65))
    (hr : mulKey (mulKey c (crownKey r)) (inverseCandidate c) = crownKey q) :
    q = ofKey c hc * r * (ofKey c hc)⁻¹ := by
  let g := ofKey c hc
  let u := ofKey (inverseCandidate c) hi
  have hg : crownKey g = c := crownKey_ofKey _ _
  have hu : crownKey u = inverseCandidate c := crownKey_ofKey _ _
  have hgu : g * u = 1 := by
    apply crownKey_injective
    rw [← mulKey_spec, hg, hu, identity_key]
    exact hm
  have hgi : u = g⁻¹ := eq_inv_of_mul_eq_one_right hgu
  apply crownKey_injective
  change crownKey q = crownKey (g * r * g⁻¹)
  rw [← hgi, ← mulKey_spec, ← mulKey_spec, hg, hu]
  exact hr.symm

end Lucchini.G0BadKeys

namespace Lucchini.G0BadKeys

open CrownF4

def witnessKey (w : Nat) : Key := (w % 256, w / 256 % 256)

def witnessIndex (w : Nat) : Nat := w / 65536

def checkEntry (reps : Nat → Key) (p : Key) (w : Nat) : Bool :=
  if Bool.and (badKey p) (Bool.not (p == (0,65))) = true then
    let c := witnessKey w
    let ci := inverseCandidate c
    decide (witnessIndex w < 21) && validKey c && validKey ci &&
      (mulKey c ci == (0,65)) &&
      (mulKey (mulKey c (reps (witnessIndex w))) ci == p)
  else true

def checkRow (reps : Nat → Key) (h : Nat) (ws : Array Nat) : Bool :=
  (List.range 256).all (fun t => checkEntry reps (t,h) (ws[t]?.getD 0))

theorem checkEntry_sound (reps : Fin 21 → Q) (keys : Nat → Key)
    (hkeys : ∀ i : Fin 21, keys i.val = crownKey (reps i))
    (q : Q) (w : Nat) (h : checkEntry keys (crownKey q) w = true)
    (hb : badKey (crownKey q) = true) (hn : q ≠ 1) :
    ∃ (i : Fin 21) (c : Q), q = c * reps i * c⁻¹ := by
  have hnkey : crownKey q ≠ (0,65) := by
    rw [← identity_key]
    exact fun he => hn (crownKey_injective he)
  have hguard : Bool.and (badKey (crownKey q)) (Bool.not (crownKey q == (0,65))) = true := by
    simp [hb, hnkey]
  unfold checkEntry at h
  rw [ite_eq_left hguard] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hidx, hc⟩, hi⟩, hm⟩, hr⟩ := h
  let i : Fin 21 := ⟨witnessIndex w, hidx⟩
  exact ⟨i, ofKey (witnessKey w) hc, conjugate_of_key_checks q (reps i)
    (witnessKey w) hc hi hm (by simpa only [← hkeys i] using hr)⟩

end Lucchini.G0BadKeys
