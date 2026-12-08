module

public import Lucchini.Research.BinaryCocycleGroup

@[expose] public section

namespace Lucchini.G0CoordinateHom

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
variable {B : BinaryCocycle V Z}

def central (z : Z) : BinaryCocycleGroup B := ⟨0,z⟩

theorem central_zero : central (B := B) 0 = 1 := rfl

theorem central_add (x y : Z) :
    central (B := B) (x+y) = central x * central y := by
  ext <;> simp [central,B.zero_left]

theorem central_commute (z : Z) (x : BinaryCocycleGroup B) :
    Commute (central z) x :=
  BinaryCocycleGroup.commute_of_base_zero _ _ rfl

/-- At one vertex, checking the parity normal forms and a linear map on
the center is sufficient for a genuine group homomorphism. -/
def ofTable (f : V → BinaryCocycleGroup B) (c : Z →+ Z)
    (hzero : f 0 = 1)
    (hmul : ∀ a b, f a * f b = f (a+b) * central (c (B.eval a b))) :
    BinaryCocycleGroup B →* BinaryCocycleGroup B where
  toFun x := f x.base * central (c x.central)
  map_one' := by simp [hzero, central_zero]
  map_mul' x y := by
    simp only [BinaryCocycleGroup.mul_base, BinaryCocycleGroup.mul_central, map_add]
    have hc := (central_commute (c x.central) (f y.base)).eq
    calc
      _ = f (x.base+y.base) * ((central (c x.central) * central (c y.central)) *
          central (c (B.eval x.base y.base))) := by rw [central_add, central_add]
      _ = (f x.base * f y.base) * central (c x.central) * central (c y.central) := by
        rw [hmul, ← mul_assoc]
        have h1 := (central_commute (B := B) (c (B.eval x.base y.base)) (central (c x.central))).eq
        have h2 := (central_commute (B := B) (c (B.eval x.base y.base)) (central (c y.central))).eq
        simp only [mul_assoc]
        rw [← mul_assoc (central (c (B.eval x.base y.base))) (central (c x.central)), h1,
          mul_assoc, h2]
      _ = _ := by simp only [mul_assoc]; rw [← mul_assoc (f y.base), ← hc, mul_assoc]

end Lucchini.G0CoordinateHom
