module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal179 : normalBlock 179 = true := by decide +kernel
theorem relation179 : relationBlock 179 = true := by decide +kernel
theorem fourth179 : fourthBlock 179 = true := by decide +kernel
theorem norm179 : normBlock 179 = true := by decide +kernel

end Lucchini.G0Replay
