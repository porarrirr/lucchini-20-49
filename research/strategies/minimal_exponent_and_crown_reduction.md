# Minimal-exponent and crown-based power reduction (unverified candidates)

Refs #1, #3, #4, #5. Primary role: formalization. Imported from the user-supplied progress patch (original local commit e0fdb19cdfbbe9ad71491d81fee3983cedbe3646, not present on GitHub). Lean 4.36.0 verification: NOT RUN. These are candidates, not registered formal declarations.

## Mathematical scope

* MinimalExponent: choose a subgroup of least cardinality among all subgroups with the full exponent. Any proper subgroup of it has strictly smaller cardinality, so cannot have the full exponent. This gives the equivalence between 20.49 and 2-generation of all finite minimal-exponent groups.
* CoprimeInvariable: choose one element of maximal prime-power order for each prime dividing the exponent. Orders survive arbitrary conjugation, so the generated subgroup has the full exponent and must equal the group by minimality. For a surjection, lift conjugators and use that image orders divide original orders.
* Nilpotent: a finite p-group has a maximal-order element realizing its exponent. A finite nilpotent group is the direct product of its Sylow subgroups; multiplying maximal-order elements from distinct primes realizes the exponent. This gives a cyclic subgroup and hence the required two-generator subgroup.

The patch attributes the crown reduction and coprime invariable generation to Detomi–Lucchini–Roney-Dougal (2014, arXiv:1410.7569). Bibliographic details and the precise crown hypotheses still require independent review.

## Crown obstruction: scope correction

Let V=F4^2, H=SL2(4), Q=V^2 : H. Assume d(Q)=3 and that the stated index-16 maximal subgroups are precisely the relevant proper subgroups surjecting onto H. Let G map onto Q with a finite 2-group kernel. A two-generated subgroup with full exponent must map onto H, since no proper subgroup of A5 has exponent divisible by 15. Its image in Q is proper and lies in a relevant maximal subgroup. Therefore a strict 2-exponent gap between G and every such maximal preimage is a **sufficient** condition for a counterexample. The converse needs proof that a preimage attaining the full exponent contains a two-generated subgroup attaining that exponent (or another argument); it is not assumed here.

For an elementary abelian 2-kernel, the proposed strict gap at exponent 8 cannot occur: an order-8 element must project to order 4 in Q, with nonidentity involution h in H. The map I+h on V has one-dimensional image equal to its kernel. For any v1,v2, some nonzero pair (alpha,beta) has (I+h)(alpha v1+beta v2)=0. Consequently alpha v1+beta v2=(I+h)u for some u, and the projected element belongs to the proper index-16 subgroup defined by that linear condition with the coboundary of u. Its lift therefore belongs to that maximal preimage. If the exponent of G has 2-part at most 4, a maximal preimage already has 2-part at least 4 from Q. This excludes the strict-gap construction, not by itself all counterexamples over Q. Related and stronger reported abelian-kernel exclusions: #43, #48, #84.

## Unreproduced reports from the patch

The source patch also reports GAP 4.12.1 maximal-subgroup counts, a SmallGroup(32,7) local action and a 1024-order p-quotient, tensor-algebra rank computations, a GR(4,2) Heisenberg experiment, and a scan of other simple groups. No complete reproducible programs or raw logs were supplied for these results. They are not promoted to experiment/refuted evidence here; see the attached failure-note summary. Prioritize the Lean candidates over overlapping crown calculations.

## Verification and handoff

Run:
```sh
lake exe cache get
lake env lean Lucchini/Research/MinimalExponent.lean
lake env lean Lucchini/Research/CoprimeInvariable.lean
lake env lean Lucchini/Research/Nilpotent.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
First unresolved formal obligation: check the least-cardinality subgroup proof and Mathlib 4.36 API names before the dependent module. Then check the Sylow direct-product and exponent-of-product interfaces. No proof of 20.49 or selected route is claimed. No Target, Result, toolchain or verifier edits.
