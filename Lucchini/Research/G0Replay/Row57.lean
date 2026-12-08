module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal57 : normalBlock 57 = true := by decide +kernel
theorem relation57 : relationBlock 57 = true := by decide +kernel
theorem fourth57 : fourthBlock 57 = true := by decide +kernel
theorem norm57 : normBlock 57 = true := by decide +kernel

end Lucchini.G0Replay
