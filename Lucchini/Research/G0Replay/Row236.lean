module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal236 : normalBlock 236 = true := by decide +kernel
theorem relation236 : relationBlock 236 = true := by decide +kernel
theorem fourth236 : fourthBlock 236 = true := by decide +kernel
theorem norm236 : normBlock 236 = true := by decide +kernel

end Lucchini.G0Replay
