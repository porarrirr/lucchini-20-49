module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Lucchini

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]

/-- A normalized two-cocycle valued in an elementary abelian central group.
Bilinearity can be checked separately; it is not needed for associativity. -/
structure BinaryCocycle (V Z : Type*) [AddCommGroup V] [AddCommGroup Z] where
  eval : V → V → Z
  zero_left : ∀ y, eval 0 y = 0
  zero_right : ∀ x, eval x 0 = 0
  condition : ∀ x y z, eval x y + eval (x+y) z = eval y z + eval x (y+z)
  two_base : ∀ x : V, x+x = 0
  two_center : ∀ z : Z, z+z = 0

/-- Packet with parity and central coordinates. -/
@[ext] structure BinaryCocycleGroup (B : BinaryCocycle V Z) where
  base : V
  central : Z

namespace BinaryCocycleGroup

variable {B : BinaryCocycle V Z}

instance : One (BinaryCocycleGroup B) := ⟨⟨0,0⟩⟩
instance : Mul (BinaryCocycleGroup B) :=
  ⟨fun x y => ⟨x.base+y.base, x.central+y.central+B.eval x.base y.base⟩⟩
instance : Inv (BinaryCocycleGroup B) :=
  ⟨fun x => ⟨x.base, x.central+B.eval x.base x.base⟩⟩

@[simp] theorem one_base : (1 : BinaryCocycleGroup B).base = 0 := rfl
@[simp] theorem one_central : (1 : BinaryCocycleGroup B).central = 0 := rfl
@[simp] theorem mul_base (x y : BinaryCocycleGroup B) : (x*y).base = x.base+y.base := rfl
@[simp] theorem mul_central (x y : BinaryCocycleGroup B) :
    (x*y).central = x.central+y.central+B.eval x.base y.base := rfl
@[simp] theorem inv_base (x : BinaryCocycleGroup B) : x⁻¹.base = x.base := rfl
@[simp] theorem inv_central (x : BinaryCocycleGroup B) :
    x⁻¹.central = x.central+B.eval x.base x.base := rfl

instance : Group (BinaryCocycleGroup B) where
  mul_assoc x y z := by
    ext
    · simp [add_assoc]
    · simp only [mul_central,mul_base]
      have h := B.condition x.base y.base z.base
      calc
        _ = (x.central+y.central+z.central) +
            (B.eval x.base y.base+B.eval (x.base+y.base) z.base) := by abel
        _ = _ := by rw [h]; abel
  one_mul x := by ext <;> simp [B.zero_left]
  mul_one x := by ext <;> simp [B.zero_right]
  inv_mul_cancel x := by
    ext
    · simp [B.two_base]
    · simp only [mul_central,inv_central,inv_base,one_central]
      calc
        _ = (x.central+x.central) + (B.eval x.base x.base+B.eval x.base x.base) := by abel
        _ = _ := by simp [B.two_center]

instance [Finite V] [Finite Z] : Finite (BinaryCocycleGroup B) :=
  Finite.of_injective (fun x => (x.base,x.central)) (fun _ _ h =>
    BinaryCocycleGroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem commute_of_base_zero (x y : BinaryCocycleGroup B) (hx : x.base = 0) :
    Commute x y := by
  show x*y = y*x
  ext <;> simp [hx, B.zero_left, B.zero_right, add_comm]

theorem commutator_base_zero (x y : BinaryCocycleGroup B) :
    (x*y*x⁻¹*y⁻¹).base = 0 := by
  simp only [mul_base, inv_base]
  calc
    _ = (x.base+x.base) + (y.base+y.base) := by abel
    _ = _ := by simp [B.two_base]

theorem pow_four (x : BinaryCocycleGroup B) : x^4 = 1 := by
  have hb : (x^2).base = 0 := by simp [pow_two, B.two_base]
  have h : (x^2)^2 = 1 := by
    rw [pow_two]
    ext <;> simp [hb, B.two_center, B.zero_left]
  simpa only [← pow_mul, Nat.reduceMul] using h

end BinaryCocycleGroup

end Lucchini
