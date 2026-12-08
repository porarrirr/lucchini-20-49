# H-only involution lifting is insufficient

Refs #3, #1, #61, #42; graph node target, exploration. See [augmentation obstruction, Section 3a](../strategies/odd-degree-involution-augmentation-obstruction.md).

Refuted auxiliary claim: for f>=3, every extension E -> SL2(2^f) by a finite abelian exponent-four kernel K, with 2K centralized by E and |K|=2^(2f+2), has an involution lift of some nonidentity involution of SL2(2^f).

Section 3a constructs the opposite for every f>=3 using the nonsplit augmentation module of dimension 2f+1, the explicit Borel 1-/2-cocycles, and restriction-corestriction. Each involution lift has order four. The proof is a paper candidate subject to independent review. Exact Python 3.13.5 checks of all cocycle and torus identities and cyclic obstruction evaluations over F8 and F32 passed; run python3 Lucchini/Research/augmentation_sharp_check.py. Lean and repository verifier not run.

The counterexample does not contain the crown base W or good translation witness. It rules out improving the kernel-size bound by H-only involution lifting under these hypotheses, not the selective crown exclusion. The next route must retain the W-action and BAD order-four relations.
