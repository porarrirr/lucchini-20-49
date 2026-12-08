# Half-crown image: affine and cyclic obstructions for a maximal return

Scope [#3](https://github.com/porarrirr/lucchini-20-49/issues/3) /
node target. This is the next case after
[#129](https://github.com/porarrirr/lucchini-20-49/pull/129), not a proof
or counterexample to 20.49. It is independent of the exponent-240
relation calculation.

Let \(N=S^m\) be the unique minimal normal subgroup of a finite group
\(G\), \(S\) nonabelian simple, and \(C\) the kernel of the action on
the simple factors. Suppose \(\pi:G\to W\rtimes H\) is onto and
kills \(N\), with \(V=\mathbf F_{2^f}^2\) natural for
\(H=SL_2(2^f)\), \(W=V\oplus V\), and \(\pi(C)=B=V\oplus0\).
More generally the image may be any single natural summand, by changing
coordinates. Assume the actual factor-stabilizer outer image has cyclic
Sylow 2-subgroups. Choose a 2-element \(g\) of maximal order in \(G\)
and an anchored cycle of length \(d\) attaining that order. Write
\(\pi(g)=(w,z,h)\), and let \(\beta\) be its outer return.

**Necessary conditions for exponent-minimality.** For *every* such
choice of witness and critical cycle, if \(G\) is exponent-minimal then:
1. \(h=1\), \(z\ne0\).
2. The induced linear functional on \(B\) for exact return retention
   is nonzero and has the form
   \(\lambda_*(v)=\operatorname{Tr}_{\mathbf F_{2^f}/\mathbf F_2}
   (c\det(v,z))\) for a unique \(c\ne0\), with \(\lambda_*(w)=1\).
3. The original return \(\beta\) lies in the cyclic group \(A\)
   of changes realizable by the permutation-kernel Sylow group on
   that cycle. In particular the distinction cannot occur between
   two outer returns of the same order in the local cyclic group.

**Reduction to the base fiber.** Write \(e_2(G)\) for the largest order
of a 2-element. If a conjugate of any maximal 2-witness maps to
\(M\rtimes H\) with \(M\) a proper \(H\)-submodule of \(W\), its preimage
has full exponent: the odd-order witnesses for each odd prime separately
can be conjugated into the preimage of \(H\), by coprime averaging on
\(W\) as in #129. If \(h\ne1\), it is an involution, and \(L=(1-h)V\)
is an \(\mathbf F_{2^f}\)-line. The residue pair \((w+L,z+L)\) is
dependent over \(\mathbf F_{2^f}\). By adjusting both coordinates
independently by vectors in \(L\), one can make the actual pair
dependent: if \(z+L=0\), set the second coordinate to zero; otherwise
choose the first coordinate to be a scalar multiple of the second.
These adjustments are achieved by conjugation by translations in
\(W\) and lift to conjugation in \(G\). A dependent pair belongs to
an \(H\)-stable proper graph \(v\mapsto av\), or to a coordinate
summand. This would give a proper full-exponent preimage. For \(h=1\)
and \(z=0\) the witness is already in such a preimage.

**Exact return.** Work modulo \(N\). Choose a Sylow 2-subgroup
containing the image of \(g\), and let \(U\) be its intersection
with \(C/N\), \(K_0=\ker(U\to B)\). It maps onto \(B\), and is
abelian since its coordinate projections are cyclic 2-groups.
As in #129, multiplying the image of \(g\) by \(u\in U\) multiplies
the outer return at the anchor by the coordinate cyclic norm
\(\lambda(u)=(\prod_{j=0}^{d-1}\bar g^j u\bar g^{-j})_i\),
an abelian homomorphism. Put \(A=\lambda(U)\), \(A_0=\lambda(K_0)\).
The induced map \(\lambda_*:B\to A/A_0\) is either zero or a linear
functional over \(\mathbf F_2\), since the cyclic quotient is also
elementary abelian. Identify its latter target with \(\mathbf F_2\).

When \(h=1,z\ne0\), a move retaining the **exact** outer return
and producing a dependent pair exists if and only if
\[
 (w+\ker\lambda_*)\cap \mathbf F_{2^f} z \ne\varnothing.
\]
Indeed \(v\in B\) with \(\lambda_*(v)=0\) can be lifted to
\(\ker\lambda\) by adjusting a lift in \(K_0\); the reverse direction
is immediate. Thus failure is exactly \(\lambda_*(w)=1\) and
\(\lambda_*(\mathbf F_{2^f}z)=0\). Any such nonzero functional
factors through the surjective determinant map \(v\mapsto\det(v,z)\).
The trace pairing on the field is nondegenerate, yielding the unique
\(c\ne0\). Over \(\mathbf F_4\) one hyperplane contains exactly one
\(\mathbf F_4\)-line, so a nonzero functional has only one exceptional
projective direction. In general the same uniqueness follows from
the trace representation as trace of a nonzero field-linear form:
on any line other than that form's kernel its image is the full field.

**Retaining the order instead of the class.** Even when the preceding
intersection is empty, every dependent pair obtained by moving in
\(B\) lifts to outer returns in the other coset \(\beta aA_0\), with
\(a\in A\setminus A_0\), and every return in that coset is attained by
varying the lift in \(K_0\) while keeping that dependent pair fixed.
The two groups \(\langle\beta\rangle\) and \(A\) are contained
in a common cyclic 2-group: the coordinate map at the anchor
takes the factor stabilizer of the 2-group \(\langle U,\bar g\rangle\)
into a 2-subgroup of the actual outer image. If \(\beta\notin A\),
every return in \(\beta A\) has the same order as \(\beta\).
Two elements of equal order of a cyclic 2-group are odd powers of
one another. Thus an actual 2-return of the original maximal order
can be powered to reach any of the new outer classes while retaining
its order. Prescribe it by the inner-base adjustment of #129 and
choose 2-returns on the other cycles. This contradicts exponent-minimality.
If \(\beta\in A\), the two parity cosets differ in possible return
orders: all odd-parity classes have order \(|A|\), all even-parity
ones have smaller order. Loss of the original *outer* order alone
does not prove loss of the actual order upstairs.

This leaves one sharply specified obligation. In the trace-obstructed
case with \(\beta\in A\), the opposite parity coset \(\beta a A_0\)
would still yield a proper full-exponent preimage if any class there
admits a 2-element of order at least \(e_2(G)/d\) in
\(\operatorname{Aut}(S)\). Hence every such class must fall strictly
below that threshold in an exponent-minimal example. This condition is
necessary, not asserted sufficient for a counterexample. Test it
first for field outer automorphisms and their cyclic return fibers;
do not infer their maxima from outer order alone.

**Checks.** `node Lucchini/Research/monolith_half_crown_return.js`
checks 4,096 affine cases over \(\mathbf F_4\) (360 misses),
3,840 quotient-line conjugation cases, and 642 cyclic parity cases.
The exact script was executed in V8. Node replay, Lean 4.36 and
repository verifier not run. Next repository verification:
`lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py`.
Independent review needed. No target, result, graph or route change.
