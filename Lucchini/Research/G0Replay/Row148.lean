module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal148 : normalBlock 148 = true := by decide +kernel
theorem relation148 : relationBlock 148 = true := by decide +kernel
theorem fourth148 : fourthBlock 148 = true := by decide +kernel
theorem norm148 : normBlock 148 = true := by decide +kernel

end Lucchini.G0Replay
