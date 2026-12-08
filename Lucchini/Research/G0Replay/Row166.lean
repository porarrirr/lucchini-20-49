module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal166 : normalBlock 166 = true := by decide +kernel
theorem relation166 : relationBlock 166 = true := by decide +kernel
theorem fourth166 : fourthBlock 166 = true := by decide +kernel
theorem norm166 : normBlock 166 = true := by decide +kernel

end Lucchini.G0Replay
