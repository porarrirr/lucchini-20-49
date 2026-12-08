import Lucchini.Research.BinaryCocycleGroup

namespace Lucchini.BinaryCocycleGroup

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
variable {B : BinaryCocycle V Z}

theorem sq_eq_sq_of_base_eq (x y : BinaryCocycleGroup B)
    (h : x.base = y.base) : x^2 = y^2 := by
  rw [pow_two, pow_two]
  ext
  · simp [B.two_base]
  · simp [B.two_center, h]

/-- For an orbit of length two, alternating conjugate-coordinate factors
    have the same product parity as the factors at the identity input. -/
theorem repeated_pair_sq_eq (u v a b : BinaryCocycleGroup B)
    (h : u.base = v.base) : ((u*a)*(v*b))^2 = (a*b)^2 := by
  apply sq_eq_sq_of_base_eq
  simp only [mul_base, h]
  calc
    _ = (v.base + v.base) + (a.base + b.base) := by abel
    _ = _ := by simp [B.two_base]

def shiftCenter (x : BinaryCocycleGroup B) (z : Z) : BinaryCocycleGroup B :=
  ⟨x.base, x.central + z⟩

@[simp] theorem shiftCenter_base (x : BinaryCocycleGroup B) (z : Z) :
    (shiftCenter x z).base = x.base := rfl

theorem shiftCenter_mul (x y : BinaryCocycleGroup B) (s t : Z) :
    shiftCenter x s * shiftCenter y t = shiftCenter (x*y) (s+t) := by
  ext
  · simp
  · simp only [mul_central, shiftCenter_base]
    change (x.central+s)+(y.central+t)+B.eval x.base y.base =
      (x.central+y.central+B.eval x.base y.base)+(s+t)
    abel

theorem shiftCenter_mul_const (x a : BinaryCocycleGroup B) (z : Z) :
    shiftCenter x z * a = shiftCenter (x*a) z := by
  simpa [shiftCenter] using (shiftCenter_mul x a z 0)

theorem map_mul_center (f : BinaryCocycleGroup B →* BinaryCocycleGroup B)
    (a : BinaryCocycleGroup B) (z : Z) (h : (f ⟨0,z⟩).base = 0) :
    f (shiftCenter a z) = shiftCenter (f a) (f ⟨0,z⟩).central := by
  have hz : shiftCenter a z = a * (⟨0,z⟩ : BinaryCocycleGroup B) := by
    ext
    · simp
    · change a.central + z = a.central + z + B.eval a.base 0
      simp [B.zero_right]
  rw [hz, map_mul]
  ext
  · simp [h]
  · change (f a).central + (f ⟨0,z⟩).central +
      B.eval (f a).base (f ⟨0,z⟩).base = (f a).central + (f ⟨0,z⟩).central
    simp [h, B.zero_right]

/-- The fourfold product only changes by the sum of the center shifts.
    Factors are listed in multiplication order (reverse path order). -/
theorem four_shifted (a b c d : BinaryCocycleGroup B) (r s t u : Z) :
    (((shiftCenter a r * shiftCenter b s) * shiftCenter c t) * shiftCenter d u) =
      shiftCenter (((a*b)*c)*d) (((r+s)+t)+u) := by
  rw [shiftCenter_mul, shiftCenter_mul, shiftCenter_mul]

/-- Central component of a parity-preserving hom on the zero-parity packets. -/
def centerAction (f : BinaryCocycleGroup B →* BinaryCocycleGroup B)
    (h : ∀ z : Z, (f ⟨0,z⟩).base = 0) : Z →+ Z where
  toFun z := (f ⟨0,z⟩).central
  map_zero' := by
    change (f (1 : BinaryCocycleGroup B)).central = 0
    rw [map_one, one_central]
  map_add' s t := by
    have he : (⟨0,s+t⟩ : BinaryCocycleGroup B) =
        (⟨0,s⟩ : BinaryCocycleGroup B) * ⟨0,t⟩ := by
      ext
      · simp
      · change s + t = s + t + B.eval 0 0
        simp [B.zero_left]
    rw [he, map_mul, mul_central]
    simp [h, B.zero_left]

end Lucchini.BinaryCocycleGroup
