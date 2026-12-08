module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal120 : normalBlock 120 = true := by decide +kernel
theorem relation120 : relationBlock 120 = true := by decide +kernel
theorem fourth120 : fourthBlock 120 = true := by decide +kernel
theorem norm120 : normBlock 120 = true := by decide +kernel

end Lucchini.G0Replay
