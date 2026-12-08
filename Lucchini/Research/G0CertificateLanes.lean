module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Lucchini.G0CertificateLanes

/-- Fixed-width lanes are numbered from the low end of the packed integer. -/
def field (width row index : Nat) : Nat := (row >>> (width*index)) % 2^width

theorem field_xor (width a b i : Nat) :
    field width (a ^^^ b) i = field width a i ^^^ field width b i := by
  rw [field, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  rfl

@[simp] theorem field_zero (width i : Nat) : field width 0 i = 0 := by simp [field]

theorem field_lt (width row i : Nat) : field width row i < 2^width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem field_append (width a b : Nat) (ha : a < 2^width) (i : Nat) :
    field width (a + (b <<< width)) i =
      if i = 0 then a else field width b (i-1) := by
  cases i with
  | zero =>
    simp [field, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha]
  | succ i =>
    have hs : (a + (b <<< width)) >>> width = b := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm b,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [field, Nat.mul_succ, Nat.add_comm (width*i) width, Nat.shiftRight_add, hs]
    simp [field]

/-- Pack `count` fields, discarding bits above `width` in each field. -/
def tabulate (width : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 % 2^width + (tabulate width n (fun i => f (i+1)) <<< width)

theorem field_tabulate (width count : Nat) (f : Nat → Nat) (i : Nat) (hi : i < count) :
    field width (tabulate width count f) i = f i % 2^width := by
  induction count generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [tabulate, field_append _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    cases i with
    | zero => simp
    | succ i => simpa using ih (fun j => f (j+1)) i (by omega)

/-- Apply a lane permutation in the output-to-input convention. -/
def shuffle (width count : Nat) (perm : Nat → Nat) (row : Nat) : Nat :=
  tabulate width count (fun i => field width row (perm i))

theorem field_shuffle (width count : Nat) (perm : Nat → Nat) (row i : Nat) (hi : i < count) :
    field width (shuffle width count perm row) i = field width row (perm i) := by
  rw [shuffle, field_tabulate _ _ _ _ hi, Nat.mod_eq_of_lt (field_lt _ _ _)]

def zipRows (width count : Nat) (f : Nat → Nat → Nat) (a b : Nat) : Nat :=
  tabulate width count (fun i => f (field width a i) (field width b i))

theorem field_zipRows (width count : Nat) (f : Nat → Nat → Nat) (a b i : Nat) (hi : i < count) :
    field width (zipRows width count f a b) i = f (field width a i) (field width b i) % 2^width :=
  field_tabulate _ _ _ _ hi

end Lucchini.G0CertificateLanes
