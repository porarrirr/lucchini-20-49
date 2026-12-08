module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal94 : normalBlock 94 = true := by decide +kernel
theorem relation94 : relationBlock 94 = true := by decide +kernel
theorem fourth94 : fourthBlock 94 = true := by decide +kernel
theorem norm94 : normBlock 94 = true := by decide +kernel

end Lucchini.G0Replay
