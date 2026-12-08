module

public import Lucchini.Research.G0PackedNormalizer
public import Lucchini.Research.CrownF4PackedWalk

@[expose] public section

namespace Lucchini.G0PackedLeftWord

open WreathLeftCoordinate CrownG0Packing G0PackedCoordinate G0FixedDirection

variable {I E Q : Type*} [Group Q]

theorem ofLeft_inv {K : Type*} [Group K] (q : Q) (f : Q → K) :
    (ofLeft q f)⁻¹ = ofLeft q⁻¹ (fun v => (f (q⁻¹*v))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  rw [ofLeft_mul, mul_inv_cancel]
  apply SemidirectProduct.ext
  · funext v
    simp [ofLeft]
  · rfl

/-- Evaluate the suffix first, since the left-array convention moves
the evaluation point by the right factor of a product. -/
def walk (B : Nat → Nat → Nat) (step : I → E → E)
    (labels : I → E → Packet) (q : E) : List I → E × Packet
  | [] => (q,(0,0))
  | i::is =>
    let r := walk B step labels q is
    (step i r.1, pmul B (labels i r.1) r.2)

def word (B : Nat → Nat → Nat) (h : checkTable B = true)
    (g : I → Q) (key : Q → E) (labels : I → E → Packet) (is : List I) :
    LabelledWreath Q (Kernel B h) :=
  (is.map fun i => ofLeft (g i) (fun q => readPacket B h (labels i (key q)))).prod

/-- Only the transition law and the three-bit bound on real vertices
are needed. No facts about non-crown keys are assumed. -/
theorem walk_spec (B : Nat → Nat → Nat) (h : checkTable B = true)
    (g : I → Q) (key : Q → E) (step : I → E → E) (labels : I → E → Packet)
    (hm : ∀ i q, step i (key q) = key (g i*q))
    (hb : ∀ i q, (labels i (key q)).1 < 8) (q : Q) (is : List I) :
    let w := word B h g key labels is
    let pw := walk B step labels (key q) is
    pw.1 = key (w.right*q) ∧ pw.2.1 < 8 ∧ readPacket B h pw.2 = toLeft w q := by
  induction is with
  | nil =>
    refine ⟨?_, Nat.zero_lt_succ 7, ?_⟩
    · change key q = key (1*q)
      simp
    · exact unpack_zero B h
  | cons i is ih =>
    let r := walk B step labels (key q) is
    let W := word B h g key labels is
    have hr : r.1 = key (W.right*q) := ih.1
    have hbound : (labels i r.1).1 < 8 := by rw [hr]; exact hb i _
    have hd : r.2.1 < 8 := ih.2.1
    have hdec : readPacket B h r.2 = toLeft W q := ih.2.2
    change step i r.1 = key ((g i * W.right)*q) ∧
      (labels i r.1).1 ^^^ r.2.1 < 8 ∧
      readPacket B h (pmul B (labels i r.1) r.2) =
        toLeft (ofLeft (g i) (fun p => readPacket B h (labels i (key p))) * W) q
    refine ⟨by rw [hr,hm,mul_assoc], ?_, ?_⟩
    · exact Nat.xor_lt_two_pow (n := 3) hbound hd
    · have hMul := unpack_mul B h (labels i r.1).1 r.2.1 (labels i r.1).2 r.2.2 hbound hd
      exact hMul.symm.trans (by
        rw [toLeft_mul, toLeft_ofLeft, ← hr, ← hdec]
        rfl)

/-- Instantiate real vertices with the two-byte crown encoding. -/
theorem crown_walk_spec (B : Nat → Nat → Nat) (h : checkTable B = true)
    (g : I → CrownF4.Q) (labels : I → Nat × Nat → Packet)
    (hb : ∀ i q, (labels i (CrownF4.crownKey q)).1 < 8) (q : CrownF4.Q) (is : List I) :
    let step := fun i p => CrownF4.mulKey (CrownF4.crownKey (g i)) p
    let w := word B h g CrownF4.crownKey labels is
    let pw := walk B step labels (CrownF4.crownKey q) is
    pw.1 = CrownF4.crownKey (w.right*q) ∧ pw.2.1 < 8 ∧
      readPacket B h pw.2 = toLeft w q :=
  walk_spec B h g CrownF4.crownKey _ labels
    (fun i p => CrownF4.mulKey_spec (g i) p) hb q is

/-- Pack variable-width data into exactly the 35-bit slots used by
the block checker. Because each slot is reduced, no carries enter
another slot. -/
def pack35 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 % 2^35 + 2^35 * pack35 n (fun i => f (i+1))

theorem field35_pack35 (n i : Nat) (f : Nat → Nat) (hi : i < n) :
    field35 (pack35 n f) i = f i % 2^35 := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [field35, pack35, Nat.add_mod]
    | succ i =>
      have hr : (pack35 (n+1) f >>> 35) = pack35 n (fun j => f (j+1)) := by
        rw [pack35, Nat.shiftRight_eq_div_pow]
        have hb := Nat.mod_lt (f 0) (by decide : 0 < 2^35)
        omega
      rw [field35, Nat.mul_succ, Nat.add_comm (35*i) 35, Nat.shiftRight_add, hr]
      exact ih i (fun j => f (j+1)) (by omega)

/-- A left crown multiplication acts separately on the translation
and complement bytes of its right-hand operand. -/
theorem left_key_factors (g : Nat × Nat) (v u : Nat) :
    CrownF4.mulKey g (v,u) =
      ((CrownF4.mulKey g (v,0)).1, (CrownF4.mulKey g (0,u)).2) := by
  rcases g with ⟨a,b⟩
  rfl

def warp35 (g : Nat × Nat) (block : Nat) : Nat :=
  pack35 256 (fun i => field35 block (CrownF4.mulKey g (i,0)).1)

theorem warp35_spec (g : Nat × Nat) (block u i : Nat) (hi : i < 256) :
    field35 (warp35 g block) i = field35 block (CrownF4.mulKey g (i,u)).1 := by
  rw [warp35, field35_pack35 256 _ _ hi, left_key_factors g i u]
  simp [field35]

def lookupWarp35 (perm : Nat → Nat) (block : Nat) : Nat :=
  pack35 256 (fun i => field35 block (perm i))

def checkPerm (g : Nat × Nat) (p : Nat → Nat) : Bool :=
  (List.range 256).all (fun i => p i == (CrownF4.mulKey g (i,0)).1)

theorem lookupWarp35_spec (g : Nat × Nat) (perm : Nat → Nat)
    (h : checkPerm g perm = true) (block u i : Nat) (hi : i < 256) :
    field35 (lookupWarp35 perm block) i = field35 block (CrownF4.mulKey g (i,u)).1 := by
  have hp : perm i = (CrownF4.mulKey g (i,0)).1 :=
    beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rw [lookupWarp35, field35_pack35 _ _ _ hi, hp, left_key_factors g i u]
  simp [field35]

/-- Eight adjacent 35-bit slots may be permuted together. The position
within the eight-slot packet is preserved by the vertex permutation. -/
def field280 (v i : Nat) : Nat := (v >>> (280*i)) % 2^280

def pack280 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 % 2^280 + 2^280 * pack280 n (fun i => f (i+1))

set_option exponentiation.threshold 280 in
theorem field280_pack280 (n i : Nat) (f : Nat → Nat) (hi : i < n) :
    field280 (pack280 n f) i = f i % 2^280 := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [field280, pack280, Nat.add_mod]
    | succ i =>
      have hr : (pack280 (n+1) f >>> 280) = pack280 n (fun j => f (j+1)) := by
        rw [pack280, Nat.shiftRight_eq_div_pow]
        have hb := Nat.mod_lt (f 0) (by decide : 0 < 2^280)
        omega
      rw [field280, Nat.mul_succ, Nat.add_comm (280*i) 280, Nat.shiftRight_add, hr]
      exact ih i (fun j => f (j+1)) (by omega)

theorem field35_field280 (v i j : Nat) (hj : j < 8) :
    field35 (field280 v i) j = field35 v (8*i+j) := by
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [field35, field280, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ha : a < 35
  · have h : 35*j+a < 280 := by omega
    have k : 280*i+(35*j+a) = 35*(8*i+j)+a := by omega
    simp [ha,h,k]
  · simp [ha]

def warp280 (g : Nat × Nat) (block : Nat) : Nat :=
  pack280 256 (fun i => field280 block (CrownF4.mulKey g (i,0)).1)

set_option exponentiation.threshold 280 in
theorem warp280_spec (g : Nat × Nat) (block u i j : Nat) (hi : i < 256) (hj : j < 8) :
    field35 (field280 (warp280 g block) i) j =
      field35 block (8*(CrownF4.mulKey g (i,u)).1+j) := by
  rw [warp280, field280_pack280 256 _ _ hi]
  have hmod : field280 block (CrownF4.mulKey g (i,0)).1 % 2^280 =
      field280 block (CrownF4.mulKey g (i,0)).1 := by simp [field280]
  rw [hmod, field35_field280 _ _ _ hj, left_key_factors g i u]

/-- Gather one lane from a vertex-major eight-lane packed row. -/
def narrow280 (block lane : Nat) : Nat :=
  pack35 256 (fun i => field35 block (8*i+lane))

theorem narrow280_spec (block lane i : Nat) (hi : i < 256) :
    field35 (narrow280 block lane) i = field35 block (8*i+lane) := by
  rw [narrow280, field35_pack35 _ _ _ hi]
  simp [field35]

def correction35 (B : Nat → Nat → Nat) (lo a : Nat) : Nat :=
  pack35 256 fun i => B (field35 lo i) a ^^^ B a (field35 lo i)

theorem correction35_spec (B : Nat → Nat → Nat) (lo a i : Nat) (hi : i < 256)
    (h : B (field35 lo i) a ^^^ B a (field35 lo i) < 2^35) :
    field35 (correction35 B lo a) i = B (field35 lo i) a ^^^ B a (field35 lo i) := by
  rw [correction35, field35_pack35 _ _ _ hi, Nat.mod_eq_of_lt h]

def inversePacket (B : Nat → Nat → Nat) (x : Packet) : Packet :=
  (x.1, x.2 ^^^ B x.1 x.1)

theorem readPacket_inverse (B : Nat → Nat → Nat) (h : checkTable B = true)
    (x : Packet) (hx : x.1 < 8) :
    readPacket B h (inversePacket B x) = (readPacket B h x)⁻¹ :=
  (unpack_inv B h _ _ hx).symm

theorem crown_signed_inverse (B : Nat → Nat → Nat) (h : checkTable B = true)
    (g : CrownF4.Q) (ls : Nat × Nat → Packet)
    (hb : ∀ q, (ls (CrownF4.crownKey q)).1 < 8) :
    (ofLeft g (fun q => readPacket B h (ls (CrownF4.crownKey q))))⁻¹ =
      ofLeft g⁻¹ (fun q => readPacket B h (inversePacket B
        (ls (CrownF4.mulKey (CrownF4.crownKey g⁻¹) (CrownF4.crownKey q))))) := by
  rw [ofLeft_inv]
  congr 1
  funext q
  rw [CrownF4.mulKey_spec]
  exact (readPacket_inverse B h _ (hb (g⁻¹*q))).symm

/-- Complement codes, in the exact dense order of the #153 export. -/
def complementCodes : List Nat := [65,20,84,148,212,56,120,184,248,44,108,172,236,81,97,113,69,21,229,181,73,217,169,57,77,157,45,253,194,210,226,242,198,22,166,118,202,154,106,58,206,94,46,190,131,147,163,179,135,23,103,247,139,91,235,59,143,223,47,127]

private theorem pack4_lt (a b c d : CrownF4.F) : CrownF4.pack4 a b c d < 256 := by
  have h0 := (CrownF4.encode a).isLt
  have h1 := (CrownF4.encode b).isLt
  have h2 := (CrownF4.encode c).isLt
  have h3 := (CrownF4.encode d).isLt
  unfold CrownF4.pack4
  omega

theorem crownKey_coverage (q : CrownF4.Q) :
    (CrownF4.crownKey q).1 < 256 ∧ (CrownF4.crownKey q).2 ∈ complementCodes := by
  let A : CrownF4.Mat := q.right
  change CrownF4.pack4 _ _ _ _ < 256 ∧ CrownF4.rowKey A ∈ complementCodes
  refine ⟨pack4_lt _ _ _ _, ?_⟩
  have ht : CrownF4.rowKey A < 256 := pack4_lt _ _ _ _
  have hdet : CrownF4.detKey (CrownF4.rowKey A) = 1 := by
    unfold CrownF4.rowKey
    rw [CrownF4.detKey_colKey, ← Matrix.det_fin_two]
    change (CrownF4.encode ((q.right : CrownF4.Mat).det)).val = 1
    rw [q.right.property]
    decide
  exact (by decide +kernel : ∀ b : Fin 256, CrownF4.detKey b.val = 1 →
    b.val ∈ complementCodes) ⟨_,ht⟩ hdet

def g0Marks : Fin 3 → CrownF4.Q := ![CrownF4.lift3,CrownF4.lift5,CrownF4.markX]

theorem g0Marks_key (i : Fin 3) :
    CrownF4.crownKey (g0Marks i) = ![(0,84),(0,148),(65,65)] i := by
  fin_cases i <;> decide

theorem g0Marks_generate : Subgroup.closure (Set.range g0Marks) = ⊤ := by
  have h : Set.range g0Marks = ({CrownF4.markX,CrownF4.lift3,CrownF4.lift5} : Set CrownF4.Q) := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [g0Marks]
    · rintro (rfl|rfl|rfl)
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [h,CrownF4.certificate_marks_generate]

end Lucchini.G0PackedLeftWord
