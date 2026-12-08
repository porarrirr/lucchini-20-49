module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal22 : normalBlock 22 = true := by decide +kernel
theorem relation22 : relationBlock 22 = true := by decide +kernel
theorem fourth22 : fourthBlock 22 = true := by decide +kernel
theorem norm22 : normBlock 22 = true := by decide +kernel

end Lucchini.G0Replay
