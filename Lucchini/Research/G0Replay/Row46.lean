module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal46 : normalBlock 46 = true := by decide +kernel
theorem relation46 : relationBlock 46 = true := by decide +kernel
theorem fourth46 : fourthBlock 46 = true := by decide +kernel
theorem norm46 : normBlock 46 = true := by decide +kernel

end Lucchini.G0Replay
