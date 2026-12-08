module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal157 : normalBlock 157 = true := by decide +kernel
theorem relation157 : relationBlock 157 = true := by decide +kernel
theorem fourth157 : fourthBlock 157 = true := by decide +kernel
theorem norm157 : normBlock 157 = true := by decide +kernel

end Lucchini.G0Replay
