# Degree 12 survives with cyclic outer Sylow 2 of order four

Scope: [#3](https://github.com/porarrirr/lucchini-20-49/issues/3),
[Draft #26](https://github.com/porarrirr/lucchini-20-49/pull/26).
This refutes the prospective strengthening “the degree-12, \(P=A_5\)
case is impossible whenever the outer Sylow 2-subgroups are cyclic,” even
if the auxiliary condition \(e_2(K)<e_2(G)\) is imposed. It is not a
counterexample to Lucchini 20.49; the constructed \(G\) is not even
exponent-minimal.

## Two V quotients in order-four coordinates

Let \(H=SL_2(4)\cong A_5\), \(V=\mathbf F_4^2\) viewed over \(\mathbf F_2\),
and \(X=H/C_5\), with \(C_5\) a Sylow 5-subgroup. There are six pairs in
\(X\), the fibers over \(Y=H/N_H(C_5)\); the stabilizer of a pair has
order 10. Put \(D=(\mathbf Z/4)^X\) and define
\(U_+\) and \(U_-\) by using values \(a_i,a_i\), respectively \(a_i,-a_i\),
on the \(i\)-th pair, with \(\sum_i a_i=0\bmod 2\). The groups are stable
under permutations by \(H\), since flipping a pair only reverses a sign
in the second description. Both groups map equivariantly by coordinate
parity onto the augmentation module \(L\subset \mathbf F_2^Y\).
The order-four extension of the companion checker identifies \(L\) with
the five-dimensional pair-constant augmentation submodule of
\(\mathbf F_2^X\) and verifies \(\dim_{\mathbf F_2}\operatorname{Hom}_H(L,V)=2\).
Any nonzero such map is onto as \(V\) is simple: \(SL_2(4)\) is
transitive on its nonzero vectors. The intersection \(U_+\cap U_-\)
consists exactly of even values on every pair, so both maps kill it.
Consequently
\[
 U=U_++U_-\ \twoheadrightarrow\ V\oplus V,\qquad
 u_++u_-\longmapsto (f(\bar u_+),f(\bar u_-))
\]
is a well-defined equivariant surjection. The sizes are 2048, 2048,
64 (intersection), and 65536 (sum). In particular, the computation over
\(\mathbf F_2^X\) does not extend to \((\mathbf Z/4)^X\).

## Realization with a unique nonabelian monolith and deficient kernel

Take \(S=PSL_2(16)\), field automorphism \(\sigma:a\mapsto a^2\) on
matrix entries. The outer class of \(\sigma\) has order 4
([ATLAS](https://brauer.maths.qmul.ac.uk/Atlas/lin/L216/)). Realize
\[
 G=S^{12}\rtimes (U\rtimes H)
 \ \le\ (S\rtimes\langle\sigma\rangle)\wr_X H
\]
by using the coordinate of \(u\) as a power of \(\sigma\) and permuting
\(X\) by \(H\). The embedding into the automorphisms of \(S^{12}\)
gives trivial centralizer of that base, and transitivity makes the
base minimal normal. Any normal subgroup disjoint from it would
centralize it, so it is the unique minimal normal subgroup.
The crown quotient is \(Q=V^2\rtimes H\) by the above surjection; put
\(K=\ker(G\to Q)\). The permutation image is \(H\), the actual
factor-stabilizer outer image is \(C_4\) (each coordinate projection
of \(U_+\) is onto), and \(b=8\).

Every 2-element of \(S\rtimes\langle\sigma\rangle\) has order at
most 8, since its fourth power belongs to \(S\), whose Sylow 2 is
the elementary abelian upper unipotent group. In the coset \(S\sigma\)
the bound 8 is attained by multiplying \(\sigma\) by the nonidentity
upper transvection over \(\mathbf F_2\), which \(\sigma\) centralizes.
The constant value 1 on all six pairs lies in \(U_+\) and is killed by
\(f\), as \(V^H=0\). Thus in \(K\) any coordinate can realize this
order 8, and \(e_2(K)=8\).

Choose an involution \(h\in H\). Its action on the six pairs has type
\(2^2 1^2\): the pair action is faithful and even because \(A_5\) is
simple and perfect. Use \(u\in U_+\) with value 1 on one moved pair and
on one fixed pair, and zero elsewhere. On a two-cycle crossing the moved
pair and its partner, the cyclic return of \((u,h)\) has outer value
1 modulo 4. Choose an inner multiplier to attain return order 8 there,
and choose 2-power-order returns on all other cycles (the primary-part
argument from the strategy note). Thus \(e_2(G)=16\), since \(h\) has
order 2 and all returns have order at most 8. This realizes the
strict deficit at the lower bound \(m=12\).

In fact the same 2-witness lies in the proper subgroup \(J\) over
\((V\oplus0)\rtimes H\), since \(u\in U_+\). Both \(G\) and \(J\) have the
same odd-primary parts: \(S^{12}\) is contained in each, their
permutation images are \(H\), and the stabilizer's outer group is a
2-group, so the odd cycle-return product formula from the strategy
note applies. Therefore \(\exp J=\exp G\). The construction refutes
only a bound inferred from the crown quotient and strict 2-deficit;
it does not give selective exponent amplification or refute 20.49.

## Verification and next obligation

Exact executable check: `node Lucchini/Research/monolith_a5_degree12.js`
(source executed in V8, Node replay and Lean verifier not run).
The program checks the pair partition, all nine degree-12 binary
submodules, the relevant Hom rank and all \(4^6\) paired coefficient
tuples. The group-exponent computation above is a paper proof
candidate, not a computational enumeration of \(G\).

Next: aim to force a maximum 2-witness inside a proper crown preimage
for more general even outer actions, rather than ruling them out just
from a strict 2-deficit. This construction gives a test for the exact
extra selectivity hypothesis. No Target, Result, graph, or route change.
