module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal131 : normalBlock 131 = true := by decide +kernel
theorem relation131 : relationBlock 131 = true := by decide +kernel
theorem fourth131 : fourthBlock 131 = true := by decide +kernel
theorem norm131 : normBlock 131 = true := by decide +kernel

end Lucchini.G0Replay
