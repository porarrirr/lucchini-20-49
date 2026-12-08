# Local fourth-power constraints alone do not exclude abelian 2-kernels

Issue #3, parent #1; graph node target. See ../strategies/crown-exponent-compression-universal-cover.md, sections 3–4.

Rejected auxiliary claim: for each of the four explicit local subgroups T of the saturated characteristic-two crown considered in that note, every extension of T by an abelian group of exponent dividing 4 in which every 2-element over a BAD image has order dividing 4 also has every lift of the specified basis pair w0 of order dividing 4.

The exact relation-module construction gives a finite extension counterexample in each tested T: take the universal extension U_T on the displayed generating tuple, quotient its free relation module mod 4 by all BAD fourth powers, and use the last free generator z. The computed residue of z^4 is nonzero. The BAD constraints hold by construction, and z has order 8. This does not imply that any local example extends to the entire nonsoluble critical crown, or that U_T itself refutes 20.49. In particular global fusion and the remaining 2-element cosets must still be imposed.

Reproduction with Python 3.13.5 (standard library, exact bitset arithmetic):

    python3 Lucchini/Research/crown_relation_cover.py --mode small
    python3 Lucchini/Research/crown_relation_cover.py --mode s3
    python3 Lucchini/Research/crown_relation_cover.py --mode one-column
    python3 Lucchini/Research/crown_relation_cover.py --mode two-columns

Orders of the four local groups are 32, 96, 128 and 256. Each returns survives=True. Full Sylow order 1024 and global crown order 15360 not tested. No GAP or Lean verification; independently review algorithm and relation-module correspondence. A global zero residue would still exclude the abelian-kernel class for this crown; a global nonzero residue would instead give a counterexample via the criterion in the strategy note.
