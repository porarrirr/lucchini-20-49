module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal59 : normalBlock 59 = true := by decide +kernel
theorem relation59 : relationBlock 59 = true := by decide +kernel
theorem fourth59 : fourthBlock 59 = true := by decide +kernel
theorem norm59 : normBlock 59 = true := by decide +kernel

end Lucchini.G0Replay
