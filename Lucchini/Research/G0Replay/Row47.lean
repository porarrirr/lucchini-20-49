module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal47 : normalBlock 47 = true := by decide +kernel
theorem relation47 : relationBlock 47 = true := by decide +kernel
theorem fourth47 : fourthBlock 47 = true := by decide +kernel
theorem norm47 : normBlock 47 = true := by decide +kernel

end Lucchini.G0Replay
