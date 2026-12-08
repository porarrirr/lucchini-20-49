module

public import Init

@[expose] public section

namespace Lucchini.PackedBinaryRows

/-- XOR of those packed columns selected by the low bits of the mask. -/
def combine : Nat → List Nat → Nat
  | _, [] => 0
  | m, c :: cs => (if m % 2 = 1 then c else 0) ^^^ combine (m / 2) cs

/-- Check a block of left coefficient rows against the same three column tables. -/
def checkRows (xs ys zs : List Nat) (rows : List (Nat × Nat × Nat)) : Bool :=
  rows.all fun (a, b, c) => (combine a xs ^^^ combine b ys ^^^ combine c zs) == 0

/-- Concatenated certificates can be checked in independent kernel calls. -/
theorem checkRows_append (xs ys zs : List Nat) (rs ss : List (Nat × Nat × Nat)) :
    checkRows xs ys zs (rs ++ ss) = (checkRows xs ys zs rs && checkRows xs ys zs ss) := by
  simp [checkRows, List.all_append]

end Lucchini.PackedBinaryRows
