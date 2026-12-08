module

public import Lucchini.Research.G0PackedLeftWord

@[expose] public section

namespace Lucchini.G0WideLane

open G0FixedDirection G0PackedLeftWord G0PackedNormalizer

def laneMask (n : Nat) : Nat := pack280 n (fun _ => 2^35-1)

def spreadLane (w j n : Nat) : Nat := (w >>> (35*j)) &&& laneMask n

theorem field35_shift (v j k : Nat) :
    field35 (v >>> (35*k)) j = field35 v (j+k) := by
  unfold field35
  rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (35*j) (35*k)]

theorem field35_and (a b i : Nat) : field35 (a &&& b) i = field35 a i &&& field35 b i := by
  rw [field35, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

set_option exponentiation.threshold 280 in
theorem spreadLane_spec (w j n i : Nat) (hi : i < n) :
    field35 (spreadLane w j n) (8*i) = field35 w (8*i+j) := by
  have hm : field35 (laneMask n) (8*i) = 2^35-1 := by
    have h := field35_field280 (laneMask n) i 0 (by decide)
    rw [Nat.add_zero] at h
    rw [← h, laneMask, field280_pack280 _ _ _ hi]
    decide
  rw [spreadLane, field35_and, field35_shift, hm]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ (by decide))

/-- A batch test on spread columns uses the same wide words as the
shift certificate, with each lane projection a shift and mask. -/
theorem field35_highImage (s c : List Nat) (a u i : Nat) :
    field35 (highImage s c a u) i =
      highImage (s.map (fun v => field35 v i)) (c.map (fun v => field35 v i)) a u := by
  simp only [highImage,field35_xor,field35_combine]

def correction280 (B : Nat → Nat → Nat) (lo a n : Nat) : Nat :=
  pack280 n fun i => B (field280 lo i) a ^^^ B a (field280 lo i)

set_option exponentiation.threshold 280 in
theorem correction280_spec (B : Nat → Nat → Nat) (lo a n i : Nat) (hi : i < n)
    (h : B (field280 lo i) a ^^^ B a (field280 lo i) < 2^35) :
    field35 (correction280 B lo a n) (8*i) = B (field280 lo i) a ^^^ B a (field280 lo i) := by
  have he := field35_field280 (correction280 B lo a n) i 0 (by decide)
  rw [Nat.add_zero] at he
  have h280 : B (field280 lo i) a ^^^ B a (field280 lo i) < 2^280 := by omega
  rw [← he, correction280, field280_pack280 n _ _ hi, Nat.mod_eq_of_lt h280]
  simpa [field35] using Nat.mod_eq_of_lt h

def spreads (n : Nat) (a : List (Nat × Nat)) : List Nat :=
  a.map (fun pair => spreadLane pair.1 pair.2 n)

def cells (i : Nat) (a : List (Nat × Nat)) : List Nat :=
  a.map (fun pair => field35 pair.1 (8*i+pair.2))

theorem packed_normalizer_lane
    (x j correction n i : Nat) (hi : i < n) (c s : List (Nat × Nat)) (a u : Nat)
    (hs : spreadLane x j n = highImage (spreads n s) (spreads n c) a u ^^^ correction) :
    field35 x (8*i+j) = highImage (cells i s) (cells i c) a u ^^^
      field35 correction (8*i) := by
  have he := congrArg (fun v => field35 v (8*i)) hs
  simpa only [field35_xor, field35_highImage, spreads, cells, List.map_map, Function.comp_def,
    spreadLane_spec _ _ _ _ hi] using he

end Lucchini.G0WideLane
