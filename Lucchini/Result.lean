module

public import Lucchini.Research.G0Replay.All

@[expose] public section

namespace Lucchini.Result

/-- The compact exponent-120 crown extension refutes Kourovka Problem 20.49. -/
theorem refutation : ¬ Kourovka.«20.49».kourovka_20_49 :=
  G0ChecksPlan.refute_of_blocks G0Replay.normal_all G0Replay.relation_all
    G0Replay.fourth_all G0Replay.norm_all

end Lucchini.Result
