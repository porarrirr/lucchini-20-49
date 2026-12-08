module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal44 : normalBlock 44 = true := by decide +kernel
theorem relation44 : relationBlock 44 = true := by decide +kernel
theorem fourth44 : fourthBlock 44 = true := by decide +kernel
theorem norm44 : normBlock 44 = true := by decide +kernel

end Lucchini.G0Replay
