module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal58 : normalBlock 58 = true := by decide +kernel
theorem relation58 : relationBlock 58 = true := by decide +kernel
theorem fourth58 : fourthBlock 58 = true := by decide +kernel
theorem norm58 : normBlock 58 = true := by decide +kernel

end Lucchini.G0Replay
