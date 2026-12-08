module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal147 : normalBlock 147 = true := by decide +kernel
theorem relation147 : relationBlock 147 = true := by decide +kernel
theorem fourth147 : fourthBlock 147 = true := by decide +kernel
theorem norm147 : normBlock 147 = true := by decide +kernel

end Lucchini.G0Replay
