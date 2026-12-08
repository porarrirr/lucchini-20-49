module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal154 : normalBlock 154 = true := by decide +kernel
theorem relation154 : relationBlock 154 = true := by decide +kernel
theorem fourth154 : fourthBlock 154 = true := by decide +kernel
theorem norm154 : normBlock 154 = true := by decide +kernel

end Lucchini.G0Replay
