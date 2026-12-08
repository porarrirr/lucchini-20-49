# Highest-degree norm relations alone are insufficient

Issue #3, parent #1, graph node target, exploration. Companion to research/strategies/noncommutative-norm-identity.md. This is an obstruction to a proposed reduction, not a counterexample to Lucchini's conjecture.

Let F=GF(4), W=M_2(F), H=SL_2(F) acting by left multiplication. For r>=8 consider the linear span in W^(tensor 2r) of w^(tensor 2r) for rank-deficient w and (w tensor h(w))^(tensor r) for all w and nonidentity involutions h. The claim that this span contains I^(tensor 2r) is false.

For matrices w,z let A=adj(w)z. The polynomial

    f(w,z)=A_11^2 (A_11^3+A_12^3)(A_11^3+A_21^3) A_11^(r-8)

is bihomogeneous of degree (r,r). It represents a linear functional on the alternating tensor positions: each monomial can be represented by one word in the tensor coordinates, so evaluating at (w tensor z)^(tensor r) gives f(w,z).

If w is singular and z=w then A=det(w) I=0, so f=0. For z=hw with h a nonidentity involution, trace(A)=det(w) trace(h)=0, so A_22=A_11. If A_11=0 then f=0. Otherwise at least one of A_12,A_21 must be nonzero: if both vanish, A is invertible scalar, which forces w invertible and h scalar, impossible for a nonidentity involution in SL_2(F). Every nonzero element of F has cube 1, so one of the parenthesized factors is zero. Hence f=0 on every proposed relation. But f(I,I)=1.

Thus retaining only rank-deficient powers and the highest-degree product terms of the norm identities misses a genuine linear obstruction for m=2r>=16. This does not show that the full inhomogeneous ideal has a surviving power: its lower-degree relations can impose additional consequences. In fact the companion proof kills all such positively graded truncated models using every homogeneous coefficient and a universal noncommutative identity. The exact next test must retain the full inhomogeneous identities.

A separate caution: the homogeneous argument cannot be applied to arbitrary nonhomogeneous algebras over arbitrary fields. For example J=t F_2[t]/(t^5) and h(t)=t+t^2+t^3+t^4 give an involutive algebra automorphism (it sends 1+t to its inverse). For any x=a t+b t^2+c t^3+d t^4, x+h(x)+xh(x) belongs to J^3 because its t and t^2 coefficients are respectively 0 and a+a^2=0. Its square vanishes. Therefore every (1+x,h) has order dividing 4 while 1+t has order 8. This is only a counterexample to the unconditional norm implication; the field and crown hypotheses do not hold.

Paper arguments; independent review pending, Lean not run.
