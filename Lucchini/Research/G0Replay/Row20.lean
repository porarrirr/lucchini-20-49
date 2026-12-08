module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal20 : normalBlock 20 = true := by decide +kernel
theorem relation20 : relationBlock 20 = true := by decide +kernel
theorem fourth20 : fourthBlock 20 = true := by decide +kernel
theorem norm20 : normBlock 20 = true := by decide +kernel

end Lucchini.G0Replay
