import Lucchini.Research.G0SharedEndpoint

namespace Lucchini.G0FourfoldAffine

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
variable {B : BinaryCocycle V Z}

def zElt (c : Z) : BinaryCocycleGroup B := ⟨0,c⟩
def lift (a : V) (c : Z) : BinaryCocycleGroup B := ⟨a,c⟩

theorem four_affine
    (hl : ∀ a b c : V, B.eval (a+b) c = B.eval a c + B.eval b c)
    (hr : ∀ a b c : V, B.eval a (b+c) = B.eval a b + B.eval a c)
    (t0 t1 t2 t3 : BinaryCocycleGroup B) (a : V) (z0 z1 z2 z3 : Z) :
    (lift a z3*t3)*(lift a z2*t2)*(lift a z1*t1)*(lift a z0*t0) =
      (t3*t2*t1*t0)*zElt (z3+z2+z1+z0 +
        B.eval a (t1.base+t3.base) + B.eval (t1.base+t3.base) a) := by
  apply BinaryCocycleGroup.ext
  · simp only [BinaryCocycleGroup.mul_base,lift,zElt]
    have h4 : (4:ℤ) • a = 0 := by rw [show (4:ℤ) = 2+2 from rfl, add_zsmul, two_zsmul, B.two_base]
    abel_nf
    rw [h4,zero_add]
  · simp only [BinaryCocycleGroup.mul_central,BinaryCocycleGroup.mul_base,lift,zElt,B.zero_right,hl,hr]
    have h2 (c : Z) : (2:ℤ) • c = 0 := by rw [two_zsmul,B.two_center]
    have h3 (c : Z) : (3:ℤ) • c = c := by rw [show (3:ℤ) = 2+1 from rfl,add_zsmul,h2,one_zsmul,zero_add]
    have h4 (c : Z) : (4:ℤ) • c = 0 := by rw [show (4:ℤ) = 2+2 from rfl,add_zsmul,h2]; simp
    have h6 (c : Z) : (6:ℤ) • c = 0 := by rw [show (6:ℤ) = 4+2 from rfl,add_zsmul,h4,h2]; simp
    abel_nf
    simp [h2,h3,h4,h6]

end Lucchini.G0FourfoldAffine

namespace Lucchini.G0BadAffine

open G0FourfoldAffine G0StripedImage G0StripedArithmetic CrownG0Packing WreathLeftCoordinate
  G0FixedDirection G0PackedCoordinate

theorem rank_add_left (a b c : V) :
    (cocycleOfCheck rankCocycle checkRank).eval (a+b) c =
      (cocycleOfCheck rankCocycle checkRank).eval a c +
        (cocycleOfCheck rankCocycle checkRank).eval b c := by
  exact (by decide +kernel : ∀ a b c : V,
    (cocycleOfCheck rankCocycle checkRank).eval (a+b) c =
      (cocycleOfCheck rankCocycle checkRank).eval a c +
        (cocycleOfCheck rankCocycle checkRank).eval b c) a b c

theorem rank_add_right (a b c : V) :
    (cocycleOfCheck rankCocycle checkRank).eval a (b+c) =
      (cocycleOfCheck rankCocycle checkRank).eval a b +
        (cocycleOfCheck rankCocycle checkRank).eval a c := by
  exact (by decide +kernel : ∀ a b c : V,
    (cocycleOfCheck rankCocycle checkRank).eval a (b+c) =
      (cocycleOfCheck rankCocycle checkRank).eval a b +
        (cocycleOfCheck rankCocycle checkRank).eval a c) a b c

variable {Q : Type*} [Group Q]

theorem toLeft_pow_four {K : Type*} [Group K] (a : LabelledWreath Q K) (v : Q) :
    toLeft (a^4) v =
      toLeft a (a.right^3*v) * toLeft a (a.right^2*v) *
        toLeft a (a.right*v) * toLeft a v := by
  rw [show (4:Nat) = 2*2 from rfl,pow_mul]
  simp [toLeft_mul,SemidirectProduct.mul_right,mul_assoc,pow_succ]

abbrev RK := Kernel rankCocycle checkRank

def sumLinear (c : Q → Z →+ Z) (s : Q → V →+ Z)
    (p v : Q) (skew : V) : (V×Z) →+ Z where
  toFun x :=
    c v x.2 + c (p^3*v) x.2 + c (p^2*v) x.2 + c (p*v) x.2 +
      (s v x.1 + s (p^3*v) x.1 + s (p^2*v) x.1 + s (p*v) x.1) +
      (cocycleOfCheck rankCocycle checkRank).eval x.1 skew +
      (cocycleOfCheck rankCocycle checkRank).eval skew x.1
  map_zero' := by
    simp [(cocycleOfCheck rankCocycle checkRank).zero_left,
      (cocycleOfCheck rankCocycle checkRank).zero_right]
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,rank_add_left,rank_add_right]
    abel

set_option maxHeartbeats 6000000 in
theorem affine_coset_four
    (c : Q → Z →+ Z) (s : Q → V →+ Z) (F : Q → RK →* RK)
    (hF : ∀ q k, F q k = lift k.base (c q k.central + s q k.base))
    (p : Q) (hp : p^4 = 1) (l : Q → RK) (v : Q) (x : RK) :
    toLeft ((embedBase F x * ofLeft p l)^4) v =
      toLeft ((ofLeft p l)^4) v *
        zElt (sumLinear c s p v ((l (p*v)).base+(l (p^3*v)).base) (x.base,x.central)) := by
  let w := embedBase F x * ofLeft p l
  have hr : w.right = p := by
    change (1 : Q)*p = p
    exact one_mul _
  have hlabel (q : Q) : toLeft w q = F (p*q) x * l q := by
    change toLeft (embedBase F x * ofLeft p l) q = _
    rw [toLeft_mul]
    change toLeft (ofLeft (1 : Q) (fun u => F u x)) (p*q) * toLeft (ofLeft p l) q = _
    rw [toLeft_ofLeft,toLeft_ofLeft]
  change toLeft (w^4) v = _
  rw [toLeft_pow_four (a := w),toLeft_pow_four (a := ofLeft p l),hr]
  simp only [hlabel,ofLeft_right,toLeft_ofLeft]
  have h0 : p*(p^3*v) = v := by rw [← mul_assoc,← pow_succ',hp,one_mul]
  have h1 : p*(p^2*v) = p^3*v := by rw [← mul_assoc,← pow_succ']
  have h2 : p*(p*v) = p^2*v := by rw [← mul_assoc,← pow_two]
  simp only [h0,h1,h2,hF]
  rw [four_affine rank_add_left rank_add_right]
  congr 1
  simp only [sumLinear, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  abel_nf

theorem involution_constant
    (c : Q → Z →+ Z) (s : Q → V →+ Z) (F : Q → RK →* RK)
    (hF : ∀ q k, F q k = lift k.base (c q k.central + s q k.base))
    (p : Q) (hp : p^2 = 1) (l : Q → RK) (v : Q) (x : RK) :
    toLeft ((embedBase F x * ofLeft p l)^4) v = toLeft ((ofLeft p l)^4) v := by
  have hp3 : p^3 = p := by rw [pow_succ,hp,one_mul]
  have hp4 : p^4 = 1 := by rw [show (4:Nat) = 2*2 from rfl,pow_mul,hp,one_pow]
  rw [affine_coset_four c s F hF p hp4]
  have hB := cocycleOfCheck rankCocycle checkRank
  have hskew : (l (p*v)).base + (l (p^3*v)).base = 0 := by
    rw [hp3]
    exact hB.two_base _
  rw [hskew]
  have h2 (z : Z) : (2:ℤ) • z = 0 := by rw [two_zsmul]; exact hB.two_center _
  have hz : sumLinear c s p v 0 (x.base,x.central) = 0 := by
    simp only [sumLinear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hp, hp3, one_mul,
      (cocycleOfCheck rankCocycle checkRank).zero_left,
      (cocycleOfCheck rankCocycle checkRank).zero_right,add_zero]
    abel_nf
    simp [h2]
  rw [hz]
  exact mul_one _

theorem axis_zero {n : Nat} (F : (Fin n → ZMod 2) →+ Z)
    (h : ∀ i, F (Pi.single i 1) = 0) (x : Fin n → ZMod 2) : F x = 0 := by
  have he := congrArg F (pi_eq_sum_univ' x)
  rw [map_sum] at he
  rw [he]
  apply Finset.sum_eq_zero
  intro i _
  have hx : x i = 0 ∨ x i = 1 := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (x i)
  rcases hx with hh|hh
  · rw [hh,zero_smul,map_zero]
  · rw [hh,one_smul,h]

def axisLow : V →+ (V × Z) where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' x y := by simp

def axisHigh : Z →+ (V × Z) where
  toFun x := (0,x)
  map_zero' := rfl
  map_add' x y := by simp

theorem prod_axis_zero (F : (V×Z) →+ Z) (l : ∀ i : Fin 3, F (Pi.single i 1,0) = 0)
    (r : ∀ i : Fin 35, F (0,Pi.single i 1) = 0) (x : V) (y : Z) : F (x,y) = 0 := by
  have hl := axis_zero (F.comp axisLow) l x
  have hr := axis_zero (F.comp axisHigh) r y
  change F (x,0) = 0 at hl
  change F (0,y) = 0 at hr
  rw [show (x,y)=(x,0)+(0,y) by simp, map_add,hl,hr,add_zero]

theorem right_pow {K : Type*} [Group K] (x : LabelledWreath Q K) (n : Nat) :
    (x^n).right = x.right^n :=
  map_pow (SemidirectProduct.rightHom : LabelledWreath Q K →* Q) x n

theorem eq_one_of_toLeft_one {K : Type*} [Group K] (w : LabelledWreath Q K)
    (hr : w.right = 1) (hl : ∀ q, toLeft w q = 1) : w = 1 := by
  apply SemidirectProduct.ext
  · funext v
    simpa [toLeft,hr] using hl v⁻¹
  · exact hr

theorem coset_four_of_axes
    (c : Q → Z →+ Z) (s : Q → V →+ Z) (F : Q → RK →* RK)
    (hF : ∀ q k, F q k = lift k.base (c q k.central + s q k.base))
    (p : Q) (hp : p^4 = 1) (l : Q → RK)
    (hbase : ∀ q, toLeft ((ofLeft p l)^4) q = 1)
    (hlow : ∀ v (i : Fin 3), sumLinear c s p v
      ((l (p*v)).base+(l (p^3*v)).base) (Pi.single i 1,0) = 0)
    (hhigh : ∀ v (i : Fin 35), sumLinear c s p v
      ((l (p*v)).base+(l (p^3*v)).base) (0,Pi.single i 1) = 0)
    (x : RK) : (embedBase F x * ofLeft p l)^4 = 1 := by
  have hr : (embedBase F x * ofLeft p l).right = p := by
    change (1 : Q)*p = p
    exact one_mul _
  apply eq_one_of_toLeft_one
  · rw [right_pow,hr,hp]
  · intro v
    rw [affine_coset_four c s F hF p hp,hbase,
      prod_axis_zero _ (hlow v) (hhigh v)]
    exact one_mul _

theorem coset_four_of_involution_base
    (c : Q → Z →+ Z) (s : Q → V →+ Z) (F : Q → RK →* RK)
    (hF : ∀ q k, F q k = lift k.base (c q k.central + s q k.base))
    (p : Q) (hp : p^2 = 1) (l : Q → RK)
    (hbase : ∀ q, toLeft ((ofLeft p l)^4) q = 1)
    (x : RK) : (embedBase F x * ofLeft p l)^4 = 1 := by
  have hr : (embedBase F x * ofLeft p l).right = p := by
    change (1 : Q)*p = p
    exact one_mul _
  apply eq_one_of_toLeft_one
  · rw [right_pow,hr,show (4:Nat)=2*2 from rfl,pow_mul,hp,one_pow]
  · intro v
    rw [involution_constant c s F hF p hp,hbase]

/-- Fourth powers at adjacent vertices are conjugate. One verified
vertex per orbit suffices for every element of the coset. -/
theorem toLeft_four_cycle {K : Type*} [Group K] (g : LabelledWreath Q K)
    (hg : g.right^4 = 1) (v : Q) :
    toLeft (g^4) (g.right*v) =
      toLeft g v * toLeft (g^4) v * (toLeft g v)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).2
  have hc : g^4*g = g*g^4 := (Commute.refl g).pow_left 4
  have he := congrArg (fun w => toLeft w v) hc
  simp only [toLeft_mul,right_pow,hg,one_mul] at he
  exact he

theorem toLeft_four_propagates {K : Type*} [Group K] (g : LabelledWreath Q K)
    (hg : g.right^4 = 1) (v : Q) (h : toLeft (g^4) v = 1) (n : Nat) :
    toLeft (g^4) (g.right^n*v) = 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hk : g.right^(n+1)*v = g.right*(g.right^n*v) := by rw [pow_succ',mul_assoc]
    rw [hk, toLeft_four_cycle g hg, ih, mul_one, mul_inv_cancel]

end Lucchini.G0BadAffine
