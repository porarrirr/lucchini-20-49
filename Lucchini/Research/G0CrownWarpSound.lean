module

public import Lucchini.Research.G0CrownWarp

@[expose] public section

namespace Lucchini.G0CrownWarp

open G0RowWarp G0CertificateLanes

set_option maxHeartbeats 0 in
private theorem program_spec (m : Fin 26) :
    ∀ i : Fin 256, valid (program m) i.val = true ∧
      input (program m) i.val = (G0Moves.move m (i.val,0)).1 := by
  fin_cases m <;> decide +kernel

def shift (m : Fin 26) (w : Nat) : Nat := warp (program m) w

theorem field_shift (m : Fin 26) (w : Nat) (p : Nat × Nat) (hp : p.1 < 256) :
    field 35 (shift m w) p.1 = field 35 w (G0Moves.move m p).1 := by
  obtain ⟨hv,he⟩ := program_spec m ⟨p.1,hp⟩
  rw [shift, field_warp _ _ _ hv, he]
  rfl

end Lucchini.G0CrownWarp
