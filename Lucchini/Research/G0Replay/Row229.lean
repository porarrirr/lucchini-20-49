module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal229 : normalBlock 229 = true := by decide +kernel
theorem relation229 : relationBlock 229 = true := by decide +kernel
theorem fourth229 : fourthBlock 229 = true := by decide +kernel
theorem norm229 : normBlock 229 = true := by decide +kernel

end Lucchini.G0Replay
