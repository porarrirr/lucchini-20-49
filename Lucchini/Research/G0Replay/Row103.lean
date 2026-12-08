module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal103 : normalBlock 103 = true := by decide +kernel
theorem relation103 : relationBlock 103 = true := by decide +kernel
theorem fourth103 : fourthBlock 103 = true := by decide +kernel
theorem norm103 : normBlock 103 = true := by decide +kernel

end Lucchini.G0Replay
