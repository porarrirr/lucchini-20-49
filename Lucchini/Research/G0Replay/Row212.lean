module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal212 : normalBlock 212 = true := by decide +kernel
theorem relation212 : relationBlock 212 = true := by decide +kernel
theorem fourth212 : fourthBlock 212 = true := by decide +kernel
theorem norm212 : normBlock 212 = true := by decide +kernel

end Lucchini.G0Replay
