module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal21 : normalBlock 21 = true := by decide +kernel
theorem relation21 : relationBlock 21 = true := by decide +kernel
theorem fourth21 : fourthBlock 21 = true := by decide +kernel
theorem norm21 : normBlock 21 = true := by decide +kernel

end Lucchini.G0Replay
