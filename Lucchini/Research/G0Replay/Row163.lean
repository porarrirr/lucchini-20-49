module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal163 : normalBlock 163 = true := by decide +kernel
theorem relation163 : relationBlock 163 = true := by decide +kernel
theorem fourth163 : fourthBlock 163 = true := by decide +kernel
theorem norm163 : normBlock 163 = true := by decide +kernel

end Lucchini.G0Replay
