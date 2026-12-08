module

public import Lucchini.Target

@[expose] public section

namespace Lucchini

/-- One direction of the exponent equality holds for every subgroup. -/
theorem exponent_subgroup_dvd {G : Type} [Group G] (H : Subgroup G) :
    Monoid.exponent H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_of_monoidHom H.subtype Subtype.val_injective

end Lucchini
