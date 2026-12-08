module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal247 : normalBlock 247 = true := by decide +kernel
theorem relation247 : relationBlock 247 = true := by decide +kernel
theorem fourth247 : fourthBlock 247 = true := by decide +kernel
theorem norm247 : normBlock 247 = true := by decide +kernel

end Lucchini.G0Replay
