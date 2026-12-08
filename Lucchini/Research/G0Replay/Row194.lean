module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal194 : normalBlock 194 = true := by decide +kernel
theorem relation194 : relationBlock 194 = true := by decide +kernel
theorem fourth194 : fourthBlock 194 = true := by decide +kernel
theorem norm194 : normBlock 194 = true := by decide +kernel

end Lucchini.G0Replay
