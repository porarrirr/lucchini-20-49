module

public import Lucchini.Research.BilinearCentralGroup
public import Lucchini.Research.LabelledWreath
public import Lucchini.Research.CrownF4PackedWalk
public import Lucchini.Research.PackedBinaryRows

@[expose] public section

namespace Lucchini.BinaryCrownLabels

open PackedBinaryRows

/-- The column vectors in a binary label use the ordinary additive group of
functions over the binary field. -/
abbrev Vector (n : Nat) := Fin n → ZMod 2

def cocycle {n : Nat} (entry : Fin n → Fin n → ZMod 2) :
    Vector n →+ Vector n →+ ZMod 2 where
  toFun u :=
    { toFun := fun v => ∑ i : Fin n, u i * ∑ j : Fin n, entry i j * v j
      map_zero' := by simp
      map_add' := by
        intro v w
        simp [mul_add, Finset.sum_add_distrib] }
  map_zero' := by ext v; simp
  map_add' := by
    intro u w
    ext v
    simp [add_mul, Finset.sum_add_distrib]

abbrev K {n : Nat} (entry : Fin n → Fin n → ZMod 2) :=
  BilinearCentralGroup (cocycle entry)

/-- Unpack the lower-triangular bits used for the scalar extension. -/
def entries {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (i j : Fin n) : ZMod 2 :=
  if i = j then bit (diagonal.testBit i) else bit ((strictLower i).testBit j)

def fromMasks {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (v : Nat) (s : Bool) : K (entries diagonal strictLower) :=
  ⟨fun i => bit (v.testBit i), bit s⟩

theorem four {n : Nat} {entry : Fin n → Fin n → ZMod 2} (x : K entry) : x^4 = 1 := by
  have hh : ∀ v : ZMod 2, v+v=0 := by decide
  apply bilinearCentral_pow_four x
  · intro v
    funext i
    exact hh (v i)
  · exact hh

theorem oneMask_sq_ne_one {n : Nat} (hn : 0 < n) (diagonal : Nat)
    (strictLower : Fin n → Nat) (s : Bool) (hdiag : diagonal.testBit 0 = true) :
    fromMasks diagonal strictLower 1 s ^ 2 ≠ 1 := by
  intro hz
  have half : bit s + bit s = 0 := by cases s <;> decide
  let j : Fin n := ⟨0, hn⟩
  have hb (i : Fin n) : bit ((1 : Nat).testBit i) = if i = j then 1 else 0 := by
    rw [show (1 : Nat) = 2^0 from rfl, Nat.testBit_two_pow]
    by_cases hi : i = j
    · subst i
      rfl
    · have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, Ne.symm h0, bit]
  have h := congrArg BilinearCentralGroup.center hz
  simp only [pow_two, bilinearCentral_mul_center, bilinearCentral_one_center] at h
  change bit s + bit s + (∑ i : Fin n, bit ((1 : Nat).testBit i) *
    ∑ k : Fin n, entries diagonal strictLower i k * bit ((1 : Nat).testBit k)) = 0 at h
  rw [half, zero_add] at h
  have hinner (i : Fin n) :
      (∑ k : Fin n, entries diagonal strictLower i k * bit ((1 : Nat).testBit k)) =
        entries diagonal strictLower i j := by
    simp [hb, mul_ite]
  simp only [hinner] at h
  have hcase : (∑ i : Fin n, bit ((1 : Nat).testBit i) * entries diagonal strictLower i j) =
      (1 : ZMod 2) := by
    rw [Finset.sum_eq_single j]
    · simp [entries, j, hdiag, bit]
    · intro i _ hi
      simp [hb, hi]
    · simp
  rw [hcase] at h
  exact one_ne_zero h

/-- The dot product of the first n bits, computed as a Boolean. -/
def dotBits : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, u, v =>
      (u.testBit 0 && v.testBit 0) ^^ dotBits n (u >>> 1) (v >>> 1)

theorem dotBits_spec (n u v : Nat) : bit (dotBits n u v) =
    ∑ i : Fin n, bit (u.testBit i) * bit (v.testBit i) := by
  induction n generalizing u v with
  | zero => simp [dotBits]
  | succ n ih =>
      rw [dotBits, bit_xor, bit_and, ih, Fin.sum_univ_succ]
      simp [Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm]

/-- One row of the lower cocycle, with the strict-lower data interpreted
literally and the diagonal installed from a separate mask. -/
def rowBits {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (i : Fin n) : Nat :=
  (strictLower i &&& (2^i.val - 1)) ||| (if diagonal.testBit i then 2^i.val else 0)

theorem rowBits_spec {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (h : ∀ i : Fin n, strictLower i < 2^i.val) (i j : Fin n) :
    bit ((rowBits diagonal strictLower i).testBit j) =
      entries diagonal strictLower i j := by
  have hd : ∀ j : Fin n, ¬ j.val < i.val → (strictLower i).testBit j = false := by
    intro j hj
    apply Nat.testBit_lt_two_pow
    exact (h i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
  unfold rowBits entries
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases e : i = j
  · subst j
    cases diagonal.testBit i <;> simp [hd]
  · have ee : i.val ≠ j.val := fun h => e (Fin.ext h)
    have hz : (if diagonal.testBit i then 2^i.val else 0).testBit j = false := by
      split <;> simp [ee]
    rw [hz]
    by_cases hh : j.val < i.val
    · simp [e, hh]
    · simp [e, hh, hd j hh]

theorem cocycle_fromMasks {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (h : ∀ i : Fin n, strictLower i < 2^i.val) (u v : Nat) :
    cocycle (entries diagonal strictLower)
      (fun i => bit (u.testBit i)) (fun i => bit (v.testBit i)) =
    ∑ i : Fin n, bit (u.testBit i) * bit (dotBits n (rowBits diagonal strictLower i) v) := by
  change (∑ i : Fin n, bit (u.testBit i) *
    ∑ j : Fin n, entries diagonal strictLower i j * bit (v.testBit j)) = _
  simp only [dotBits_spec, rowBits_spec diagonal strictLower h]

def xorAll : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorAll bs

theorem bit_xorAll_ofFn {n : Nat} (f : Fin n → Bool) :
    bit (xorAll (List.ofFn f)) = ∑ i : Fin n, bit (f i) := by
  induction n with
  | zero => simp [xorAll]
  | succ n ih =>
    rw [List.ofFn_succ, xorAll, bit_xor, ih, Fin.sum_univ_succ]

/-- A directly executable Boolean scalar for the multiplication of two packed labels. -/
def cocycleBits {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (u v : Nat) : Bool :=
  xorAll (List.ofFn fun i => u.testBit i && dotBits n (rowBits diagonal strictLower i) v)

theorem cocycleBits_spec {n : Nat} (diagonal : Nat) (strictLower : Fin n → Nat)
    (h : ∀ i : Fin n, strictLower i < 2^i.val) (u v : Nat) :
    bit (cocycleBits diagonal strictLower u v) =
      cocycle (entries diagonal strictLower) (fun i => bit (u.testBit i))
        (fun i => bit (v.testBit i)) := by
  rw [cocycle_fromMasks diagonal strictLower h, cocycleBits, bit_xorAll_ofFn]
  simp only [bit_and]

theorem fromMasks_mul {n : Nat} (diagonal : Nat) (rows : Fin n → Nat)
    (h : ∀ i : Fin n, rows i < 2^i.val) (u v : Nat) (s t : Bool) :
    fromMasks diagonal rows u s * fromMasks diagonal rows v t =
      fromMasks diagonal rows (u ^^^ v) (s ^^ t ^^ cocycleBits diagonal rows u v) := by
  apply BilinearCentralGroup.ext
  · funext i
    change bit (u.testBit i) + bit (v.testBit i) = bit ((u ^^^ v).testBit i)
    rw [Nat.testBit_xor, bit_xor]
  · change bit s + bit t + cocycle (entries diagonal rows) (fun i => bit (u.testBit i))
      (fun i => bit (v.testBit i)) = bit (s ^^ t ^^ cocycleBits diagonal rows u v)
    simp only [bit_xor, cocycleBits_spec diagonal rows h]

theorem fromMasks_inv {n : Nat} (diagonal : Nat) (rows : Fin n → Nat)
    (h : ∀ i : Fin n, rows i < 2^i.val) (v : Nat) (s : Bool) :
    (fromMasks diagonal rows v s)⁻¹ =
      fromMasks diagonal rows v (s ^^ cocycleBits diagonal rows v v) := by
  have hneg : ∀ v : ZMod 2, -v = v := by decide
  apply BilinearCentralGroup.ext
  · funext i
    exact hneg (bit (v.testBit i))
  · change -(bit s) + cocycle (entries diagonal rows) (fun i => bit (v.testBit i))
      (fun i => bit (v.testBit i)) = bit (s ^^ cocycleBits diagonal rows v v)
    simp only [hneg, bit_xor, cocycleBits_spec diagonal rows h]

abbrev PackedLabel := Nat × Bool

def mulBits {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (u v : PackedLabel) : PackedLabel :=
  (u.1 ^^^ v.1, u.2 ^^ v.2 ^^ cocycleBits d rows u.1 v.1)

def invBits {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (v : PackedLabel) : PackedLabel :=
  (v.1, v.2 ^^ cocycleBits d rows v.1 v.1)

/-- `true` denotes an inverse letter; the input lists the labels in walk order. -/
def wordBits {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (w : List (PackedLabel × Bool)) : PackedLabel :=
  w.foldl (fun acc (v, neg) => mulBits d rows acc
    (if neg then invBits d rows v else v)) (0, false)

theorem wordBits_spec {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (h : ∀ i : Fin n, rows i < 2^i.val) (w : List (PackedLabel × Bool)) :
    (let z := wordBits d rows w; fromMasks d rows z.1 z.2) =
      (w.map fun (v, neg) => if neg then (fromMasks d rows v.1 v.2)⁻¹
          else fromMasks d rows v.1 v.2).prod := by
  let decode (a : PackedLabel) := fromMasks d rows a.1 a.2
  have h1 : decode (0, false) = 1 := by ext i <;> simp [decode, fromMasks]
  let toBits (x : PackedLabel × Bool) := if x.2 then invBits d rows x.1 else x.1
  have hMul (a b : PackedLabel) : decode (mulBits d rows a b) = decode a * decode b :=
    (fromMasks_mul d rows h a.1 b.1 a.2 b.2).symm
  have hInv (x : PackedLabel × Bool) :
      decode (toBits x) = if x.2 then (decode x.1)⁻¹ else decode x.1 := by
    rcases x with ⟨⟨v,s⟩,neg⟩
    cases neg
    · rfl
    · exact (fromMasks_inv d rows h v s).symm
  have fold (l : List (PackedLabel × Bool)) (a : PackedLabel) :
      decode (l.foldl (fun acc x => mulBits d rows acc (toBits x)) a) =
        decode a * (l.map fun x => if x.2 then (decode x.1)⁻¹ else decode x.1).prod := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih, hMul, hInv]
      simp [mul_assoc]
  have hf := fold w (0,false)
  rw [h1, one_mul] at hf
  exact hf

/-- Interpret the packed certificate table as labels on the actual crown. -/
def crownLabels {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (table : Fin 3 → Nat × Nat → PackedLabel) (i : Fin 3) (q : CrownF4.Q) :
    K (entries d rows) :=
  let a := table i (CrownF4.crownKey q)
  fromMasks d rows a.1 a.2

theorem crown_wordBits_spec {n : Nat} (d : Nat) (rows : Fin n → Nat)
    (h : ∀ i : Fin n, rows i < 2^i.val)
    (table : Fin 3 → Nat × Nat → PackedLabel) (q : CrownF4.Q)
    (w : List (LabelledCayleyReplay.Letter (Fin 3))) :
    let z := wordBits d rows
      (LabelledCayleyReplay.labelsAlongKey CrownF4.stepKey table (CrownF4.crownKey q) w)
    fromMasks d rows z.1 z.2 =
      (LabelledCayleyReplay.eval CrownF4.marks (crownLabels d rows table) w).left q := by
  rw [LabelledCayleyReplay.labelsAlongKey_spec CrownF4.marks CrownF4.crownKey
    CrownF4.stepKey table CrownF4.stepKey_spec q w,
    LabelledCayleyReplay.eval_left]
  refine (wordBits_spec d rows h _).trans ?_
  have hm :
      (LabelledCayleyReplay.labelsAlong CrownF4.marks (fun i q => table i (CrownF4.crownKey q))
        q w).map (fun (a,s) => (fromMasks d rows a.1 a.2,s)) =
      LabelledCayleyReplay.labelsAlong CrownF4.marks (crownLabels d rows table) q w :=
    LabelledCayleyReplay.labelsAlong_map CrownF4.marks
      (fun i q => table i (CrownF4.crownKey q))
      (fun a : PackedLabel => fromMasks d rows a.1 a.2) q w
  rw [← hm, LabelledCayleyReplay.productSigned, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨⟨v,s⟩,b⟩ _
  rfl

/-- The three limbs of the regenerated rank-20 diagonal, little-endian. -/
def core20Diag : Nat :=
  0x871f33ce3cf84d3b + 2^64 * 0xae21e7e319c1a733 + 2^128 * 0x3480c7aac00

theorem core20Diag_bit0 : core20Diag.testBit 0 = true := by decide

/-- Any full label table agreeing with the two recorded X edges of the
rank-20 certificate makes X have order eight. This does not check the
rest of the label table or any forbidden-lift condition. -/
theorem core20_mark_order_eight (row : Fin 173 → Nat)
    (l : Fin 3 → CrownF4.Q → K (entries core20Diag row))
    (htree : l 0 1 = 1)
    (hchord : l 0 CrownF4.markX = fromMasks core20Diag row 1 false) :
    orderOf (labelledMark CrownF4.marks l 0) = 8 := by
  apply labelledMark_order_eight CrownF4.marks l 0
  · exact CrownF4.good_pow_two CrownF4.markX CrownF4.markX_good
  · exact htree
  · change l 0 CrownF4.markX ^ 2 ≠ 1
    rw [hchord]
    exact oneMask_sq_ne_one (by decide) core20Diag row false core20Diag_bit0
  · exact four

end Lucchini.BinaryCrownLabels
