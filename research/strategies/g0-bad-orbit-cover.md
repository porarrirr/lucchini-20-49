# Bad crown conjugacy coverage, independently of the wreath payload

Refs #5, #149, #152, #154, #156–#158. This concerns the exact G0 quotient
Q, not an alternative group or an additional forbidden-norm heuristic.

For all 15,360 Q keys, independently classify x by x^4 = 1 and not
good (an invertible pure translation). The identity is separate: its
kernel has exponent dividing four. For each of the remaining 3,915 BAD
keys the certificate supplies j and s with x*s = s*r_j, where the r_j
are in the exact order of #152's 21 representatives. On the actual
quotient, conjugacy is checked without evaluating inverses. All words
use just the three positive marks 512, 768, 65, or in sparse Lean
coordinates (0,84), (0,148), (65,65).

For p:G→Q surjective and any lift y of x, choose a lift t of s. Then
p(t^-1*y*t)=r_j. If *every* lift of r_j has fourth power 1, so does y.
It would not suffice to check only one representative lift.

The exported arrays shard by the 60 sparse complement keys from #158;
a zero row denotes no witness, and a nonzero row stores j+1 (j is
zero-based) in the low 5 bits. The remaining bits encode the conjugator
word (base four, low digit first, digit 0 is padding). Path limits: 8
for conjugators, 13 for representative words. The Lean module proposes
a Bool kernel checker, soundness via injective crownKey, the cover
from shard checks, and the lift transfer. It depends on #158.

Validation: actual quotient via #152 at immutable
`40abaabb248dcfd1489e0be0259623c6333a246e`; V8 executed an independent
polynomial-reduced F4 sparse-key multiplication in addition to #152's
group product. Full 15,360-key classification and all 3,915 witnesses
passed, including a swapped-class negative control. Complement key
ordering matched the exact #158 source. No G0 payload needed.
`node Lucchini/Research/g0_bad_orbit_cover.js PATH_TO/g0_wreath_presentation_audit.js --table`
recreates the numeric certificate (JSON).

Lean compilation and repository harness **not run**. Next: overlay
onto #158 and run
`lake env lean Lucchini/Research/G0BadOrbitCoverData.lean`.
Then generate/measure independent `decide +kernel` checks
`shardOK coverRep coverRow h = true` for all 60 h, collect the
proofs into `checks`, and link the representative words to the
norm checks in #156 or #157. No Target, Result, graph, or verifier edit.
