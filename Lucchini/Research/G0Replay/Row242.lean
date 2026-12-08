module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal242 : normalBlock 242 = true := by decide +kernel
theorem relation242 : relationBlock 242 = true := by decide +kernel
theorem fourth242 : fourthBlock 242 = true := by decide +kernel
theorem norm242 : normBlock 242 = true := by decide +kernel

end Lucchini.G0Replay
