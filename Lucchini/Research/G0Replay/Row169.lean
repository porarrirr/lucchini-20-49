module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal169 : normalBlock 169 = true := by decide +kernel
theorem relation169 : relationBlock 169 = true := by decide +kernel
theorem fourth169 : fourthBlock 169 = true := by decide +kernel
theorem norm169 : normBlock 169 = true := by decide +kernel

end Lucchini.G0Replay
