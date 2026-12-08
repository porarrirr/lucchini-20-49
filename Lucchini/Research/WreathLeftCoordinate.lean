module

public import Lucchini.Research.LabelledWreath

@[expose] public section

namespace Lucchini.WreathLeftCoordinate

variable {Q K : Type*} [Group Q] [Group K]

/-- The left-walk array at a vertex is the right-walk label at the
inverse vertex shifted by the inverse endpoint. -/
def ofLeft (q : Q) (f : Q → K) : LabelledWreath Q K :=
  ⟨fun v => f (q⁻¹ * v⁻¹), q⟩

def toLeft (w : LabelledWreath Q K) (v : Q) : K :=
  w.left (v⁻¹ * w.right⁻¹)

@[simp] theorem ofLeft_right (q : Q) (f : Q → K) : (ofLeft q f).right = q := rfl

@[simp] theorem toLeft_ofLeft (q : Q) (f : Q → K) (v : Q) :
    toLeft (ofLeft q f) v = f v := by
  simp [toLeft, ofLeft]

@[simp] theorem ofLeft_toLeft (w : LabelledWreath Q K) :
    ofLeft w.right (toLeft w) = w := by
  apply SemidirectProduct.ext
  · funext v
    simp [toLeft, ofLeft, mul_assoc]
  · rfl

/-- Formula used in PR #149: the second factor moves the evaluation
point by left multiplication, while the labels themselves retain order. -/
theorem ofLeft_mul (q r : Q) (f g : Q → K) :
    ofLeft q f * ofLeft r g = ofLeft (q*r) (fun v => f (r*v) * g v) := by
  apply SemidirectProduct.ext
  · funext v
    rw [labelledWreath_mul_left]
    simp [ofLeft, mul_assoc]
  · rfl

theorem toLeft_mul (a b : LabelledWreath Q K) (v : Q) :
    toLeft (a*b) v = toLeft a (b.right*v) * toLeft b v := by
  rw [← ofLeft_toLeft a, ← ofLeft_toLeft b, ofLeft_mul, toLeft_ofLeft]
  simp

theorem order_eight_of_two_left_labels (q : Q) (f : Q → K)
    (hq : q^2 = 1) (hroot : f 1 = 1) (hmark : f q ^ 2 ≠ 1)
    (hK : ∀ k : K, k^4 = 1) : orderOf (ofLeft q f) = 8 := by
  have hs : (ofLeft q f)^2 = ofLeft (1 : Q) (fun v => f (q*v) * f v) := by
    rw [pow_two, ofLeft_mul, ← pow_two q, hq]
  have h4 : toLeft ((ofLeft q f)^4) 1 = f q ^ 2 := by
    rw [show (4:Nat) = 2*2 from rfl, pow_mul, hs, pow_two, ofLeft_mul, toLeft_ofLeft]
    simp [hroot, pow_two]
  have h8 : (ofLeft q f)^8 = 1 := by
    rw [show (8:Nat) = 2*4 from rfl, pow_mul]
    apply labelledWreath_pow_eq_one_of_right_one _ _ 4 hK
    rw [hs, ofLeft_right]
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · intro h
    change (ofLeft q f)^4 = 1 at h
    exact hmark (h4.symm.trans (congrArg (fun w : LabelledWreath Q K => toLeft w 1) h))
  · exact h8

end Lucchini.WreathLeftCoordinate
