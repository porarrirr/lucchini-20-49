module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal223 : normalBlock 223 = true := by decide +kernel
theorem relation223 : relationBlock 223 = true := by decide +kernel
theorem fourth223 : fourthBlock 223 = true := by decide +kernel
theorem norm223 : normBlock 223 = true := by decide +kernel

end Lucchini.G0Replay
