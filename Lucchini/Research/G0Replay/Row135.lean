module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal135 : normalBlock 135 = true := by decide +kernel
theorem relation135 : relationBlock 135 = true := by decide +kernel
theorem fourth135 : fourthBlock 135 = true := by decide +kernel
theorem norm135 : normBlock 135 = true := by decide +kernel

end Lucchini.G0Replay
