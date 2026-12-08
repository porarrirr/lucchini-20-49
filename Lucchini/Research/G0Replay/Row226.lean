module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal226 : normalBlock 226 = true := by decide +kernel
theorem relation226 : relationBlock 226 = true := by decide +kernel
theorem fourth226 : fourthBlock 226 = true := by decide +kernel
theorem norm226 : normBlock 226 = true := by decide +kernel

end Lucchini.G0Replay
