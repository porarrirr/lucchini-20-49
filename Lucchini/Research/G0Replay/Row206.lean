module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal206 : normalBlock 206 = true := by decide +kernel
theorem relation206 : relationBlock 206 = true := by decide +kernel
theorem fourth206 : fourthBlock 206 = true := by decide +kernel
theorem norm206 : normBlock 206 = true := by decide +kernel

end Lucchini.G0Replay
