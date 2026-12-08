module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal106 : normalBlock 106 = true := by decide +kernel
theorem relation106 : relationBlock 106 = true := by decide +kernel
theorem fourth106 : fourthBlock 106 = true := by decide +kernel
theorem norm106 : normBlock 106 = true := by decide +kernel

end Lucchini.G0Replay
