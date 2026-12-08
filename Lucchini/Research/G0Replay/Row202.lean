module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal202 : normalBlock 202 = true := by decide +kernel
theorem relation202 : relationBlock 202 = true := by decide +kernel
theorem fourth202 : fourthBlock 202 = true := by decide +kernel
theorem norm202 : normBlock 202 = true := by decide +kernel

end Lucchini.G0Replay
