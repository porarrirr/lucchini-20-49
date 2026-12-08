module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal127 : normalBlock 127 = true := by decide +kernel
theorem relation127 : relationBlock 127 = true := by decide +kernel
theorem fourth127 : fourthBlock 127 = true := by decide +kernel
theorem norm127 : normBlock 127 = true := by decide +kernel

end Lucchini.G0Replay
