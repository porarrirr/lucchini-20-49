module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal184 : normalBlock 184 = true := by decide +kernel
theorem relation184 : relationBlock 184 = true := by decide +kernel
theorem fourth184 : fourthBlock 184 = true := by decide +kernel
theorem norm184 : normBlock 184 = true := by decide +kernel

end Lucchini.G0Replay
