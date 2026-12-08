module

public import Lucchini.Research.G0PackedCoordinate
public import Lucchini.Research.WreathLeftCoordinate

@[expose] public section

namespace Lucchini.G0FixedDirection

open CrownG0Packing PackedBinaryRows G0PackedCoordinate

/-- The three arbitrary central translations on the binary parity space. -/
def shiftMap (cols : Fin 3 → Nat) : V →+ Z where
  toFun x j := ∑ i : Fin 3, x i * bit ((cols i).testBit j)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_mul, Finset.sum_add_distrib]

/-- If the center map fixes the cocycle, arbitrary central shifts of
the three parity generators give a genuine coordinate homomorphism. -/
def fixingHom (B : Nat → Nat → Nat) (h : checkTable B = true) (c : Z →+ Z)
    (s : V →+ Z) (hc : ∀ a b : V, c ((cocycleOfCheck B h).eval a b) =
      (cocycleOfCheck B h).eval a b) : Kernel B h →* Kernel B h where
  toFun x := ⟨x.base, c x.central + s x.base⟩
  map_one' := by ext i <;> simp
  map_mul' x y := by
    apply BinaryCocycleGroup.ext
    · rfl
    · change c (x.central+y.central+(cocycleOfCheck B h).eval x.base y.base) +
          s (x.base+y.base) = _
      change _ = (c x.central+s x.base) + (c y.central+s y.base) +
          (cocycleOfCheck B h).eval x.base y.base
      simp only [map_add,hc]
      abel

def checkDirection (B : Nat → Nat → Nat) (z : Nat) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    (B a b == 0) || (B a b == z)

theorem fixes_table_of_direction (B : Nat → Nat → Nat) (h : checkTable B = true)
    (z : Nat) (hs : checkDirection B z = true)
    (c : Z →+ Z) (hc : c (CrownG0Packing.central z) = CrownG0Packing.central z) (a b : V) :
    c ((cocycleOfCheck B h).eval a b) = (cocycleOfCheck B h).eval a b := by
  simp only [checkDirection, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at hs
  change c (CrownG0Packing.central (B (enc3 a) (enc3 b))) =
    CrownG0Packing.central (B (enc3 a) (enc3 b))
  rcases hs _ (enc3_lt a) _ (enc3_lt b) with hz|he
  · rw [hz, central_zero, map_zero]
  · rw [he, hc]

def fixedPointHom (B : Nat → Nat → Nat) (h : checkTable B = true)
    (z : Nat) (hd : checkDirection B z = true)
    (cols : Fin 35 → Nat) (s : Fin 3 → Nat)
    (hc : combine z (List.ofFn cols) = z) : Kernel B h →* Kernel B h :=
  fixingHom B h (centerMap cols) (shiftMap s)
    (fixes_table_of_direction B h z hd _ (by rw [centerMap_spec, hc]))

/-- A block stores 35 bits per crown vertex in increasing order. -/
def field35 (v i : Nat) : Nat := (v >>> (35*i)) % 2^35

theorem field35_xor (v w i : Nat) :
    field35 (v ^^^ w) i = field35 v i ^^^ field35 w i := by
  rw [field35, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  rfl

def repeat35 (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => z + 2^35 * repeat35 z n

theorem field35_repeat (z n i : Nat) (hz : z < 2^35) (hi : i < n) :
    field35 (repeat35 z n) i = z := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp [field35, repeat35, Nat.add_mod]
      exact hz
    | succ i =>
      have hs : (repeat35 z (n+1) >>> 35) = repeat35 z n := by
        rw [repeat35, Nat.shiftRight_eq_div_pow]
        omega
      rw [field35, Nat.mul_succ, Nat.add_comm (35*i) 35, Nat.shiftRight_add, hs]
      exact ih i (by omega)

theorem block_coverage (a b c d z n : Nat) (hz : z < 2^35)
    (h : a ^^^ b ^^^ c ^^^ d = repeat35 z n) (i : Nat) (hi : i < n) :
    field35 a i ^^^ field35 b i ^^^ field35 c i ^^^ field35 d i = z := by
  have he := congrArg (fun v => field35 v i) h
  simpa only [field35_xor, field35_repeat z n i hz hi] using he

def markedDirection : Nat := 843055104

theorem combine_marked (cols : Fin 35 → Nat) :
    combine markedDirection (List.ofFn cols) =
      cols 22 ^^^ cols 25 ^^^ cols 28 ^^^ cols 29 := by
  simp [markedDirection, List.ofFn_succ, combine, Nat.xor_assoc]

theorem exported_block_fixed
    (a b c d : Nat) (cols : Fin 35 → Nat) (n i : Nat) (hi : i < n)
    (he : a ^^^ b ^^^ c ^^^ d = repeat35 markedDirection n)
    (h22 : cols 22 = field35 a i) (h25 : cols 25 = field35 b i)
    (h28 : cols 28 = field35 c i) (h29 : cols 29 = field35 d i) :
    combine markedDirection (List.ofFn cols) = markedDirection := by
  rw [combine_marked, h22, h25, h28, h29]
  exact block_coverage a b c d markedDirection n (by decide) he i hi

/-- Assemble checked coordinate maps into a single homomorphism into
the base group. This does not assert normalization by the marked lifts. -/
def embedBase {Q K : Type*} [Group Q] [Group K]
    (f : Q → K →* K) : K →* LabelledWreath Q K where
  toFun x := WreathLeftCoordinate.ofLeft 1 (fun q => f q x)
  map_one' := by
    apply SemidirectProduct.ext
    · funext v
      simp [WreathLeftCoordinate.ofLeft]
    · rfl
  map_mul' x y := by
    rw [WreathLeftCoordinate.ofLeft_mul]
    simp only [map_mul, one_mul]

theorem embedBase_injective {Q K : Type*} [Group Q] [Group K]
    (f : Q → K →* K) (hroot : ∀ x, f 1 x = x) : Function.Injective (embedBase f) := by
  intro x y h
  have hh := congrArg (fun w : LabelledWreath Q K => WreathLeftCoordinate.toLeft w 1) h
  change WreathLeftCoordinate.toLeft (WreathLeftCoordinate.ofLeft 1 (fun q => f q x)) 1 =
    WreathLeftCoordinate.toLeft (WreathLeftCoordinate.ofLeft 1 (fun q => f q y)) 1 at hh
  simpa only [WreathLeftCoordinate.toLeft_ofLeft, hroot] using hh

end Lucchini.G0FixedDirection
