module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal65 : normalBlock 65 = true := by decide +kernel
theorem relation65 : relationBlock 65 = true := by decide +kernel
theorem fourth65 : fourthBlock 65 = true := by decide +kernel
theorem norm65 : normBlock 65 = true := by decide +kernel

end Lucchini.G0Replay
