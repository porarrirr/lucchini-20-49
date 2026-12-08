import Lucchini.Research.G0StripedWord

namespace Lucchini.G0StripedImage

open G0StripedArithmetic G0StripedWord G0PackedCoordinate G0PackedNormalizer
  CrownG0Packing G0FixedDirection G0PackedLeftWord PackedBinaryRows

def constPlane (b : Bool) : Nat := repeat35 (if b then topSlot else 0) 256

theorem laneBit_const (b : Bool) (i : Nat) (hi : i < 256) : laneBit (constPlane b) i = b := by
  cases b <;> rw [laneBit, constPlane, field35_repeat _ _ _ (by decide) hi] <;> decide

theorem packParity_test (a : Nat) (ha : a < 8) :
    packParity (a.testBit 0) (a.testBit 1) (a.testBit 2) = a := by
  exact (by decide : ∀ i : Fin 8,
    packParity (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) = i.val) ⟨a,ha⟩

def imageStripe (S : Fin 3 → Nat) (C : Fin 35 → Nat) (a u : Nat) : Stripe :=
  ⟨constPlane (a.testBit 0), constPlane (a.testBit 1), constPlane (a.testBit 2),
    highImage (List.ofFn S) (List.ofFn C) a u⟩

theorem read_imageStripe (S : Fin 3 → Nat) (C : Fin 35 → Nat) (a u i : Nat)
    (ha : a < 8) (hi : i < 256) :
    read (imageStripe S C a u) i =
      (a, highImage (List.ofFn fun j => field35 (S j) i)
        (List.ofFn fun j => field35 (C j) i) a u) := by
  simp only [G0StripedArithmetic.read, imageStripe, laneBit_const _ _ hi, packParity_test a ha,
    highImage, field35_xor, field35_combine, List.map_ofFn]
  rfl

def centerCols (C : Nat → Fin 35 → Nat) (k : Key) : Fin 35 → Nat :=
  fun j => field35 (C k.2 j) k.1

def shiftCols (S : Nat → Fin 3 → Nat) (k : Key) : Fin 3 → Nat :=
  fun j => field35 (S k.2 j) k.1

theorem checkRank : checkTable rankCocycle = true := by decide +kernel

theorem checkRankDir : checkDirection rankCocycle markedDirection = true := by decide +kernel

def coord (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (q : CrownF4.Q) : Kernel rankCocycle checkRank →* Kernel rankCocycle checkRank :=
  fixedPointHom rankCocycle checkRank markedDirection checkRankDir
    (centerCols C (CrownF4.crownKey q)) (shiftCols S (CrownF4.crownKey q)) (hC q)

theorem coord_imageStripe (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (a u : Nat) (ha : a < 8) (q : CrownF4.Q) :
    readPacket rankCocycle checkRank
      (read (imageStripe (S (CrownF4.crownKey q).2) (C (CrownF4.crownKey q).2) a u)
        (CrownF4.crownKey q).1) =
      coord S C hC q (unpack rankCocycle checkRank a u) := by
  rw [read_imageStripe _ _ _ _ _ ha (crownKey_coverage q).1]
  unfold coord
  rw [coordinate_high]
  rfl

variable {I : Type*}

/-- Comparison labels do not need their own data table: they are
computed from the same 38 columns used by the base embedding. -/
theorem mem_base_of_shared_tables (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (hT : ∀ l q, isStripedAt (T l (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (w : List I) (a u : Nat) (ha : a < 8)
    (hright : (w.map g).prod = 1)
    (hc : ∀ j ∈ complementCodes, (evalBlock (CrownF4.crownKey ∘ g) T j w).2 =
      imageStripe (S j) (C j) a u) :
    word rankCocycle checkRank g CrownF4.crownKey (labels T) w ∈ (embedBase (coord S C hC)).range :=
  mem_base_of_evalBlock checkRank g T hT (coord S C hC) w
    (unpack rankCocycle checkRank a u) (fun j => imageStripe (S j) (C j) a u)
    hright (coord_imageStripe S C hC a u ha) hc

end Lucchini.G0StripedImage
