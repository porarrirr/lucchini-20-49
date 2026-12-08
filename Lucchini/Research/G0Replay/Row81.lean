module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal81 : normalBlock 81 = true := by decide +kernel
theorem relation81 : relationBlock 81 = true := by decide +kernel
theorem fourth81 : fourthBlock 81 = true := by decide +kernel
theorem norm81 : normBlock 81 = true := by decide +kernel

end Lucchini.G0Replay
