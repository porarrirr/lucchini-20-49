module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal190 : normalBlock 190 = true := by decide +kernel
theorem relation190 : relationBlock 190 = true := by decide +kernel
theorem fourth190 : fourthBlock 190 = true := by decide +kernel
theorem norm190 : normBlock 190 = true := by decide +kernel

end Lucchini.G0Replay
