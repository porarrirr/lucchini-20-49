module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal210 : normalBlock 210 = true := by decide +kernel
theorem relation210 : relationBlock 210 = true := by decide +kernel
theorem fourth210 : fourthBlock 210 = true := by decide +kernel
theorem norm210 : normBlock 210 = true := by decide +kernel

end Lucchini.G0Replay
