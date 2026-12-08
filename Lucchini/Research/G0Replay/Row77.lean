module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal77 : normalBlock 77 = true := by decide +kernel
theorem relation77 : relationBlock 77 = true := by decide +kernel
theorem fourth77 : fourthBlock 77 = true := by decide +kernel
theorem norm77 : normBlock 77 = true := by decide +kernel

end Lucchini.G0Replay
