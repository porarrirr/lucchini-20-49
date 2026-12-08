# Full Sylow fourth-power conditions are not sufficient

Refs #3, #1, draft #19, graph node target. Rejected auxiliary assertion: for the full Sylow 2 subgroup P of Q=(F4^2)^2 semidirect SL2(4), all BAD fourth-power relations in the universal abelian exponent-4-kernel cover force the fourth power of the designated full-rank base witness to be trivial.

Counterevidence: the explicit character in Lucchini/Research/crown_determinant_transfer_certificate.py, mode full, sends the designated fourth power to 2 in Z/4 and annihilates every transferred cycle for all 360 order-4 cyclic subgroups and 123 BAD involutions. The same control succeeds for the order-512 one-transvection subgroup and the order-1536 SL2(2) subgroup with the entire F4 base. The affine Python solver independently checked each original constraint; the checker contains its exact bitset certificate. These are local extension counterexamples to the auxiliary assertion, not to 20.49. In contrast, global Q gives a 3049-row binary contradiction after odd-order averaging, as described in the accompanying strategy note. Thus global conjugation/fusion cannot be dropped.

An initial mixed-pivot Z/4 elimination appeared to kill the witness but failed independent certificate validation; the invalid step treated an even leading coefficient as an entirely even row. That calculation was discarded. Do not cite it as evidence. Corrected exact elimination and the explicit single-character tests both support local survival.

Reproduction: python3 Lucchini/Research/crown_determinant_transfer_certificate.py --mode full (also --mode one, --mode s3full, --mode global). Python 3.13.5. Original computations passed; consolidated submitted file not yet run from a checkout, Lean not run. This does not refute the original conjecture.
