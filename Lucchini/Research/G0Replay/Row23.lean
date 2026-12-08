module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal23 : normalBlock 23 = true := by decide +kernel
theorem relation23 : relationBlock 23 = true := by decide +kernel
theorem fourth23 : fourthBlock 23 = true := by decide +kernel
theorem norm23 : normBlock 23 = true := by decide +kernel

end Lucchini.G0Replay
