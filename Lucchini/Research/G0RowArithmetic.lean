module

public import Lucchini.Research.G0CertificateLanes
public import Lucchini.Research.G0RowWarp
public import Lucchini.Research.G0CertificateEval
public import Lucchini.Research.G0FixedDirection

@[expose] public section

namespace Lucchini.G0RowArithmetic

open G0CertificateLanes
open G0RowWarp
open G0CertificateEval

structure Row where
  a : Nat
  b : Nat
  c : Nat
  z : Nat
  deriving DecidableEq

def zero : Row := ⟨0,0,0,0⟩

def mask (p : Bool) : Nat := if p then 2^35-1 else 0

def bits (a b c : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat

def parity (r : Row) (i : Nat) : Nat :=
  bits (field 35 r.a i != 0) (field 35 r.b i != 0) (field 35 r.c i != 0)

def label (r : Row) (i : Nat) : Nat := pack (parity r i) (field 35 r.z i)

def valid (r : Row) (i : Nat) : Prop :=
  ∃ a b c : Bool, field 35 r.a i = mask a ∧ field 35 r.b i = mask b ∧ field 35 r.c i = mask c

def dir : Nat := 0x648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c9000000192000000324000000648000000c900000019200000032400000

private theorem dir_eq : dir = G0FixedDirection.repeat35 G0FixedDirection.markedDirection 256 := by
  decide +kernel

def mul (x y : Row) : Row :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c,
    x.z ^^^ y.z ^^^ (((x.b &&& y.b) ^^^ (x.c &&& y.a)) &&& dir)⟩

def inv (x : Row) : Row :=
  ⟨x.a, x.b, x.c, x.z ^^^ (((x.b &&& x.b) ^^^ (x.c &&& x.a)) &&& dir)⟩

theorem mask_xor (a b : Bool) : mask a ^^^ mask b = mask (a ^^ b) := by cases a <;> cases b <;> decide

theorem mask_and (a b : Bool) : mask a &&& mask b = mask (a && b) := by cases a <;> cases b <;> decide

theorem mask_ne_zero (a : Bool) : (mask a != 0) = a := by cases a <;> decide

theorem bits_lt (a b c : Bool) : bits a b c < 8 := by cases a <;> cases b <;> cases c <;> decide

theorem bits_xor (a b c d e f : Bool) :
    bits (a ^^ d) (b ^^ e) (c ^^ f) = bits a b c ^^^ bits d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem valid_zero (i : Nat) : valid zero i := ⟨false,false,false,by simp [zero,mask]⟩

theorem label_zero (i : Nat) : label zero i = 0 := by simp [label,zero,parity,bits,pack]

theorem valid_mul {x y : Row} {i : Nat} (hx : valid x i) (hy : valid y i) : valid (mul x y) i := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := hx
  obtain ⟨d,e,f,hd,he,hf⟩ := hy
  exact ⟨a ^^ d,b ^^ e,c ^^ f,by simp [mul,field_xor,ha,hb,hc,hd,he,hf,mask_xor]⟩

theorem valid_inv {x : Row} {i : Nat} (hx : valid x i) : valid (inv x) i := hx

theorem label_mul (B : Nat → Nat → Nat)
    (hB : ∀ a b c d e f : Bool, B (bits a b c) (bits d e f) =
      (mask ((b && e) ^^ (c && d)) &&& G0FixedDirection.markedDirection))
    {x y : Row} {i : Nat} (hi : i < 256) (hx : valid x i) (hy : valid y i) :
    label (mul x y) i = mulLabel B (label x i) (label y i) := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := hx
  obtain ⟨d,e,f,hd,he,hf⟩ := hy
  have hp (v z : Nat) (hv : v < 8) : pack v z % 8 = v ∧ pack v z / 8 = z := by unfold pack; omega
  have hh : field 35 dir i = G0FixedDirection.markedDirection :=
    dir_eq.symm ▸ G0FixedDirection.field35_repeat _ _ _ (by decide) hi
  simp only [label, mul, parity, field_xor, field_and, ha,hb,hc,hd,he,hf,mask_xor,mask_and,
    mask_ne_zero, bits_xor, mulLabel, (hp _ _ (bits_lt a b c)).1, (hp _ _ (bits_lt a b c)).2,
    (hp _ _ (bits_lt d e f)).1, (hp _ _ (bits_lt d e f)).2, hh, hB]

theorem label_inv (B : Nat → Nat → Nat)
    (hB : ∀ a b c d e f : Bool, B (bits a b c) (bits d e f) =
      (mask ((b && e) ^^ (c && d)) &&& G0FixedDirection.markedDirection))
    {x : Row} {i : Nat} (hi : i < 256) (hx : valid x i) :
    label (inv x) i = invLabel B (label x i) := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := hx
  have hp (v z : Nat) (hv : v < 8) : pack v z % 8 = v ∧ pack v z / 8 = z := by unfold pack; omega
  have hh : field 35 dir i = G0FixedDirection.markedDirection :=
    dir_eq.symm ▸ G0FixedDirection.field35_repeat _ _ _ (by decide) hi
  simp only [label, inv, parity, field_xor, field_and, ha,hb,hc,mask_xor,mask_and,
    mask_ne_zero, invLabel, (hp _ _ (bits_lt a b c)).1, (hp _ _ (bits_lt a b c)).2, hh, hB]

end Lucchini.G0RowArithmetic
