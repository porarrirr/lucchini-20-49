module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal172 : normalBlock 172 = true := by decide +kernel
theorem relation172 : relationBlock 172 = true := by decide +kernel
theorem fourth172 : fourthBlock 172 = true := by decide +kernel
theorem norm172 : normBlock 172 = true := by decide +kernel

end Lucchini.G0Replay
