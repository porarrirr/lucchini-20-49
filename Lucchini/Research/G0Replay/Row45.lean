module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal45 : normalBlock 45 = true := by decide +kernel
theorem relation45 : relationBlock 45 = true := by decide +kernel
theorem fourth45 : fourthBlock 45 = true := by decide +kernel
theorem norm45 : normBlock 45 = true := by decide +kernel

end Lucchini.G0Replay
