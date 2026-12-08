module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal113 : normalBlock 113 = true := by decide +kernel
theorem relation113 : relationBlock 113 = true := by decide +kernel
theorem fourth113 : fourthBlock 113 = true := by decide +kernel
theorem norm113 : normBlock 113 = true := by decide +kernel

end Lucchini.G0Replay
