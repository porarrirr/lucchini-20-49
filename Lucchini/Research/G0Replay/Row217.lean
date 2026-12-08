module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal217 : normalBlock 217 = true := by decide +kernel
theorem relation217 : relationBlock 217 = true := by decide +kernel
theorem fourth217 : fourthBlock 217 = true := by decide +kernel
theorem norm217 : normBlock 217 = true := by decide +kernel

end Lucchini.G0Replay
