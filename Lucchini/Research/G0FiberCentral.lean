module

public import Lucchini.Research.G0CertificateChecks
public import Lucchini.Research.G0BadLifts
public import Lucchini.Research.G0BaseNormalizer

@[expose] public section

namespace Lucchini.ActualG0Data

open CrownG0Packing
open CrownF4 (Q)
open G0CoordinateHom WreathLeftCoordinate G0CertificateEval

abbrev W := LabelledWreath Q K

def centerAt (q : Q) : Z →+ Z := G0PackedCoordinate.centerMap (centerCols q)

theorem point_central (q : Q) (z : Z) : point q (G0CoordinateHom.central z) =
    G0CoordinateHom.central (centerAt q z) := by
  apply BinaryCocycleGroup.ext
  · rfl
  · change centerAt q z + G0FixedDirection.shiftMap (shiftCols q) 0 = _
    rw [map_zero, add_zero]
    rfl

def coordNorm (r : Q) : Nat → Q → Z →+ Z
  | 0, _ => 0
  | n+1, q => coordNorm r n (r*q) + centerAt (r*q)

theorem toLeft_central_mul (g : W) (z : Z) (q : Q) :
    toLeft (baseHom (G0CoordinateHom.central z) * g) q =
      G0CoordinateHom.central (centerAt (g.right*q) z) * toLeft g q := by
  rw [toLeft_mul]
  change toLeft (ofLeft 1 (fun r => point r (G0CoordinateHom.central z))) (g.right*q) * _ = _
  rw [toLeft_ofLeft, point_central]

theorem toLeft_central_pow (g : W) (z : Z) (n : Nat) (q : Q) :
    toLeft ((baseHom (G0CoordinateHom.central z) * g)^n) q =
      G0CoordinateHom.central (coordNorm g.right n q z) * toLeft (g^n) q := by
  induction n generalizing q with
  | zero => simp [coordNorm, G0CoordinateHom.central_zero, toLeft_one]
  | succ n ih =>
    simp only [pow_succ _ n]
    rw [toLeft_mul, toLeft_central_mul]
    rw [toLeft_mul]
    have hRight : (baseHom (G0CoordinateHom.central z) * g).right = g.right := one_mul _
    rw [hRight, ih]
    simp only [coordNorm, AddMonoidHom.add_apply, central_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (toLeft (g^n) (g.right*q)),
      (central_commute _ _).eq.symm, mul_assoc]

theorem fourth_of_low_and_norm (g : W) (k : K)
    (hLow : ∀ i : Fin 8, (baseHom (fromPacked i.val) * g)^4 = 1)
    (hNorm : ∀ q : Q, ∀ j : Fin 35, coordNorm g.right 4 q (Pi.single j 1) = 0) :
    (baseHom k * g)^4 = 1 := by
  let i : Fin 8 := ⟨enc3 k.base, enc3_lt _⟩
  have hi : fromPacked i.val = (⟨k.base, 0⟩ : K) := by
    unfold fromPacked unpack
    rw [Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, central_zero]
    exact BinaryCocycleGroup.ext ((by decide : ∀ v : V, low (enc3 v) = v) k.base) rfl
  have hk : k = G0CoordinateHom.central k.central * fromPacked i.val := by
    rw [hi]
    ext <;> simp [G0CoordinateHom.central, (cocycleOfCheck B table_ok).zero_left]
  let t := baseHom (fromPacked i.val) * g
  have ht : t^4 = 1 := hLow i
  have htr : t.right = g.right := one_mul _
  rw [hk, map_mul, mul_assoc]
  change (baseHom (G0CoordinateHom.central k.central) * t)^4 = 1
  apply eq_of_left_checks
  · change SemidirectProduct.rightHom ((baseHom (G0CoordinateHom.central k.central) * t)^4) =
      SemidirectProduct.rightHom (1 : W)
    rw [map_pow, map_one]
    change (1 * t.right)^4 = 1
    rw [one_mul]
    exact (map_pow (SemidirectProduct.rightHom : W →* Q) t 4).symm.trans
      ((congrArg (SemidirectProduct.rightHom : W →* Q) ht).trans rfl)
  · intro q
    rw [toLeft_central_pow, htr, ht,
      G0BadLifts.additive_zero_of_bit_basis _ (hNorm q), G0CoordinateHom.central_zero, one_mul]

end Lucchini.ActualG0Data
