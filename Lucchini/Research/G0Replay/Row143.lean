module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal143 : normalBlock 143 = true := by decide +kernel
theorem relation143 : relationBlock 143 = true := by decide +kernel
theorem fourth143 : fourthBlock 143 = true := by decide +kernel
theorem norm143 : normBlock 143 = true := by decide +kernel

end Lucchini.G0Replay
