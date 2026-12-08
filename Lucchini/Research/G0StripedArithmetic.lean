import Lucchini.Research.G0PackedLeftWord

namespace Lucchini.G0StripedArithmetic

open G0FixedDirection G0PackedCoordinate G0PackedLeftWord

/-- Binary planes use one complete 35-bit slot per vertex, all bits
set when that plane is one. This lets a rank-one cocycle act on a
whole block by AND and XOR. -/
structure Stripe where
  bit0 : Nat
  bit1 : Nat
  bit2 : Nat
  high : Nat
  deriving DecidableEq

def topSlot : Nat := 2^35-1

def laneBit (v i : Nat) : Bool := (field35 v i).testBit 0

def isPlaneAt (v i : Nat) : Prop :=
  field35 v i = if laneBit v i then topSlot else 0

def packParity (a b c : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat

def read (s : Stripe) (i : Nat) : Packet :=
  (packParity (laneBit s.bit0 i) (laneBit s.bit1 i) (laneBit s.bit2 i),field35 s.high i)

def rankCocycle (a b : Nat) : Nat :=
  if (a.testBit 1 && b.testBit 1) ^^ (a.testBit 2 && b.testBit 0)
  then markedDirection else 0

def stripeMul (x y : Stripe) (n : Nat) : Stripe :=
  let dir := repeat35 markedDirection n
  ⟨x.bit0 ^^^ y.bit0, x.bit1 ^^^ y.bit1, x.bit2 ^^^ y.bit2,
    x.high ^^^ y.high ^^^ ((x.bit1 &&& y.bit1 &&& dir) ^^^ (x.bit2 &&& y.bit0 &&& dir))⟩

theorem field35_and (v w i : Nat) :
    field35 (v &&& w) i = field35 v i &&& field35 w i := by
  rw [field35, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

theorem laneBit_xor (x y i : Nat) : laneBit (x ^^^ y) i = (laneBit x i ^^ laneBit y i) := by
  rw [laneBit, field35_xor, Nat.testBit_xor]
  rfl

theorem packParity_xor (a b c d e f : Bool) :
    packParity (a^^d) (b^^e) (c^^f) = packParity a b c ^^^ packParity d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem rankCocycle_bits (a b c d e f : Bool) :
    rankCocycle (packParity a b c) (packParity d e f) =
      if (b && e) ^^ (c && d) then markedDirection else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem read_stripeMul (x y : Stripe) (n i : Nat) (hi : i < n)
    (hx1 : isPlaneAt x.bit1 i) (hx2 : isPlaneAt x.bit2 i)
    (hy0 : isPlaneAt y.bit0 i) (hy1 : isPlaneAt y.bit1 i) :
    read (stripeMul x y n) i = pmul rankCocycle (read x i) (read y i) := by
  apply Prod.ext
  · simp only [read, stripeMul, pmul, laneBit_xor, packParity_xor]
  · simp only [read, stripeMul, pmul, field35_xor, field35_and, rankCocycle_bits]
    rw [field35_repeat _ _ _ (by decide) hi]
    unfold isPlaneAt at hx1 hx2 hy0 hy1
    rw [hx1,hx2,hy0,hy1]
    generalize laneBit x.bit1 i = a, laneBit x.bit2 i = b,
      laneBit y.bit0 i = c, laneBit y.bit1 i = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem isPlaneAt_xor (a b i : Nat) (ha : isPlaneAt a i) (hb : isPlaneAt b i) :
    isPlaneAt (a ^^^ b) i := by
  unfold isPlaneAt at *
  rw [field35_xor, laneBit_xor, ha, hb]
  cases laneBit a i <;> cases laneBit b i <;> rfl

def isStripedAt (s : Stripe) (i : Nat) : Prop :=
  isPlaneAt s.bit0 i ∧ isPlaneAt s.bit1 i ∧ isPlaneAt s.bit2 i

theorem stripeMul_valid (x y : Stripe) (n i : Nat)
    (hx : isStripedAt x i) (hy : isStripedAt y i) : isStripedAt (stripeMul x y n) i :=
  ⟨isPlaneAt_xor _ _ i hx.1 hy.1,
    isPlaneAt_xor _ _ i hx.2.1 hy.2.1,
    isPlaneAt_xor _ _ i hx.2.2 hy.2.2⟩

def encodePlane (m n : Nat) : Nat := pack35 n (fun i => if m.testBit i then topSlot else 0)

theorem encodePlane_valid (m n i : Nat) (hi : i < n) :
    isPlaneAt (encodePlane m n) i := by
  simp only [isPlaneAt, laneBit, encodePlane, field35_pack35 _ _ _ hi]
  cases m.testBit i <;> rfl

end Lucchini.G0StripedArithmetic
