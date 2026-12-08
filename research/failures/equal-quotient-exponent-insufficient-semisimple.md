# Equal quotient exponent need not give equal preimage exponent (even with a semisimple kernel)

Affected issues #1, #2, #3; graph node target. This refutes an auxiliary implication, not 20.49.

False claim: for a finite G with semisimple normal subgroup N, every two-generated subgroup B of G/N having the full quotient exponent has a preimage with full exponent in G. Even allowing arbitrary lifts of its prescribed generating pair does not repair this claim.

Take G=S5 x C2, N=A5 x 1, so G/N=C2 x C2. Let B=1 x C2 in the quotient. Then exp(B)=exp(G/N)=2. But pi^(-1)(B)=A5 x C2, of exponent 30, whereas exp(G)=60 (S5 has elements of orders 4, 3 and 5). Every lift of an element of B lies in this proper preimage, so no pair lifting a generating pair of B can preserve 60. The group G itself is not a counterexample to 20.49.

Failure mechanism: the quotient's first-coordinate element controls whether lifts can exhibit order four. Merely retaining the quotient exponent does not retain that fiber.

A viable replacement is Proposition A in [the semisimple lifting note](../strategies/socle-exponent-lifting-17125.md): for a fixed two-generated B, one CAN preserve the full exponent of its preimage; selecting B with a full-exponent preimage is a separate mathematical obligation.

Reproduce with Python 3.13.5 from repository root:
 
    python3 Lucchini/Research/socle_exponent_lift_check.py

The script checks this example using explicit permutations and exact lcms, and also checks prescribed pair lifting in four finite groups. Local run passed; not a GAP library search or a Lean verification. Executed source blob 954df197a0b9606a38ea9f4f67a2b7d4f8661732.
