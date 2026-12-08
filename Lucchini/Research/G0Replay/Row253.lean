module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal253 : normalBlock 253 = true := by decide +kernel
theorem relation253 : relationBlock 253 = true := by decide +kernel
theorem fourth253 : fourthBlock 253 = true := by decide +kernel
theorem norm253 : normBlock 253 = true := by decide +kernel

end Lucchini.G0Replay
