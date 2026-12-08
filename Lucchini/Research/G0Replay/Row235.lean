module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal235 : normalBlock 235 = true := by decide +kernel
theorem relation235 : relationBlock 235 = true := by decide +kernel
theorem fourth235 : fourthBlock 235 = true := by decide +kernel
theorem norm235 : normBlock 235 = true := by decide +kernel

end Lucchini.G0Replay
