# Kernel-checked BAD quotient coverage

Refs #5, #149, #152, #159, #160. The quotient witness data is unchanged
from #159 at `97311e4bce7f1c626f4622a073784751898d4506`. The original
`by group` proof of the final conjugation identity did not close in
Lean 4.36.0. This branch uses the injectivity of the conjugation
automorphism to transfer fourth-power vanishing instead.

`G0BadOrbitCover.representativeKeysCertified` checks all 21 keys in
the specified order. `G0BadOrbitCover.allShards` checks the 60 blocks
of 256 keys; `G0BadOrbitCover.closedCover` concludes that every
nonidentity quotient element whose fourth power is one and that is not
a good translation is conjugate to one of the specified representatives.
As in #159, the cover concerns 3,915 nonidentity bad keys. The identity
case is handled separately by the candidate kernel's exponent-four
statement. Verifying fourth powers for all lifts of the 21
representatives remains a separate obligation.

Verified in Lean 4.36.0 with unchanged data and the patched checker:
the core and data modules compiled, and the dedicated replay module
compiled with ordinary kernel decision checks in 221.804 seconds.

    lake build +Lucchini.Research.G0BadOrbitCoverVerified
