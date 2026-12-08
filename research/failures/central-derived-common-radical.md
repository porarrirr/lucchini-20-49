# A universal common radical does not exist in the reduced alternating-form module

Refs #3, #1, target (exploration); companion strategy central-derived-schreier-rank.md.

Exact rejected auxiliary claim: the intersection of the radicals of all H-invariant binary alternating forms on A = F4_triv direct sum ker(F2[H]->M2(F4)) direct sum H1(ker(C3*C5->H),F2), H=SL2(F4), is nonzero.

The 83-dimensional H-module is defined and derived in the strategy note. Construct the 3403 alternating coefficients, impose the two H-generator actions, and solve the rank-3322 binary system. For each of its 81 independent forms stack all 83 rows of the associated alternating matrix. Exact stacked rank is 83, so the intersection of radicals is zero. Also the determinant summand admits a nonzero alternating pairing; it cannot simply be discarded by H-invariance. Nevertheless each individual invariant form has radical of dimension at least 13 by the natural-module socle/head imbalance and parity, and a rank-70 form exists.

Reproduce: python3 Lucchini/Research/central_derived_schreier_rank_check.py (Python 3.13.5, executed, source blob f8550ff1679b45400b11cafe8372e5fbc897c032). This disproves only the common-radical shortcut, not Lucchini 20.49, and the exhibited forms are not selective group extensions. Retain the center-action, square-map, extension and forbidden-power constraints in any continued search. Lean verification not run.
