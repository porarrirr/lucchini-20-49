module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal139 : normalBlock 139 = true := by decide +kernel
theorem relation139 : relationBlock 139 = true := by decide +kernel
theorem fourth139 : fourthBlock 139 = true := by decide +kernel
theorem norm139 : normBlock 139 = true := by decide +kernel

end Lucchini.G0Replay
