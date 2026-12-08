module

public import Lucchini.Research.G0ChecksPlan

@[expose] public section

namespace Lucchini.G0Replay

open G0ChecksPlan G0CertificateEval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem normal91 : normalBlock 91 = true := by decide +kernel
theorem relation91 : relationBlock 91 = true := by decide +kernel
theorem fourth91 : fourthBlock 91 = true := by decide +kernel
theorem norm91 : normBlock 91 = true := by decide +kernel

end Lucchini.G0Replay
