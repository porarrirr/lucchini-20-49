import Lucchini.Research.Exponent

namespace Lucchini

/-- Two quotient maps that jointly separate points determine the exponent. -/
theorem exponent_eq_lcm_of_joint_quotients
    {G A B : Type*} [Group G] [Group A] [Group B]
    (f : G →* A) (g : G →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hinj : Function.Injective (fun x => (f x, g x))) :
    Monoid.exponent G = Nat.lcm (Monoid.exponent A) (Monoid.exponent B) := by
  have h := Monoid.exponent_dvd_of_monoidHom (f.prod g) hinj
  rw [Monoid.exponent_prod] at h
  exact Nat.dvd_antisymm h
    (Nat.lcm_dvd (MonoidHom.exponent_dvd hf) (MonoidHom.exponent_dvd hg))

/-- If a subgroup still maps onto the first projection and retains the exponent of the
second projection, it retains the full exponent of a subdirect product. -/
theorem exponent_subgroup_eq_of_joint_quotients
    {G A B : Type*} [Group G] [Group A] [Group B]
    (f : G →* A) (g : G →* B)
    (hjoint : Function.Injective (fun x => (f x, g x)))
    (U : Subgroup G) (hU : Function.Surjective (f.comp U.subtype))
    (hexp : Monoid.exponent B ∣ Monoid.exponent U) :
    Monoid.exponent U = Monoid.exponent G := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_monoidHom U.subtype Subtype.val_injective)
  have h := Monoid.exponent_dvd_of_monoidHom (f.prod g) hjoint
  rw [Monoid.exponent_prod] at h
  exact h.trans (Nat.lcm_dvd (MonoidHom.exponent_dvd hU) hexp)

end Lucchini
