# Pair-only fourth-power tests fail for class-three exponent-four kernels

Refs #3, #54, graph node target (exploration). The auxiliary assertion
that constant, single-generator and ordered-pair tests suffice for
every forbidden coset of a class-three exponent-four 2-kernel is false.

Take G=UT_5(F_2), K the kernel of the last adjacent entry map G -> C2,
t=I+E_45, and generators I+E_12, I+E_23, I+E_34, I+E_35 of K.
Then |K|=512, exp K=4, class K=3. Every tested word of length at most
two followed by t has fourth power 1; the three adjacent generators
followed by t have fourth power I+E_15. The full proof and generating
argument are in ../strategies/nilpotent-kernel-support-tests.md.
Run python3 Lucchini/Research/nilpotent_support_check.py; Python 3.13.5
checked all 21 short words and the order-eight witness. No GAP search,
no Lean verification. This refutes only the pair-only shortcut at
class three, not the valid class-two theorem or Lucchini 20.49.
