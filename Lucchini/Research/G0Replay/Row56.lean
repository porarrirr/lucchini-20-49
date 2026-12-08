module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal56 : normalBlock 56 = true := by decide +kernel
theorem relation56 : relationBlock 56 = true := by decide +kernel
theorem fourth56 : fourthBlock 56 = true := by decide +kernel
theorem norm56 : normBlock 56 = true := by decide +kernel

end Lucchini.G0Replay
