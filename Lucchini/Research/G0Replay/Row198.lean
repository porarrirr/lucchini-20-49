module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal198 : normalBlock 198 = true := by decide +kernel
theorem relation198 : relationBlock 198 = true := by decide +kernel
theorem fourth198 : fourthBlock 198 = true := by decide +kernel
theorem norm198 : normBlock 198 = true := by decide +kernel

end Lucchini.G0Replay
