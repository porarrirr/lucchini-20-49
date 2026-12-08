# Local selective-order-eight extensions with abelian kernel

## Status

Exact finite computation, not a proof or counterexample for the target conjecture.
This is a local test of the abelian-kernel relation-module approach of #18/#19.
No change to the Lean target, selected route or graph. The full crown has not
been tested here. The calculation also does not test compatibility of the local
extensions.

## Claim and construction

Write Q = Mat_2(F4) ⋊ SL_2(F4), with left matrix multiplication as the action.
Use the following subgroups generated inside Q (base elements are written as
matrices and complement elements as matrices tagged separately):

* Q_1 = <E11, E22, swap>, order 32.
* Q_2 = <I_base, swap, upper>, order 96, with complement SL_2(F2).
* Q_3 = <I_base, upper, diag(a,a^2)>, order 192, with complement A4,
  where a^2+a+1=0 in F4.

Here swap = [[0,1],[1,0]] and upper = [[1,1],[0,1]].

In each Q_i call an element bad if it is a 2-element and is either outside
the base or has singular base matrix. The identity is bad. Let F be free
on the indicated generators, R the kernel of F -> Q_i, and
A = R/[R,R]R^4, a free Z/4 module of rank 1+2|Q_i|. For each bad q choose
a word t_q lifting q. All 2-elements of Q have order dividing four:
a 2-element of SL_2(F4) has square one, and the base has exponent two.
Consequently t_q^4 lies in R. Define D inside A by all t_q^4 and
N_q(A), where N_q=1+q+q^2+q^3 acts by conjugation on A. The identity
contributes zero. For r in R the class of (r t_q)^4 equals the class
of t_q^4 plus N_q([r]) (using the corresponding conjugation convention).
Thus D is precisely the span of fourth powers of all lifts of all bad
elements. This set is invariant under conjugation by F, so D is Q_i-stable.

The quotient of F by the preimage of D in R is a finite extension of Q_i
with abelian kernel A/D of exponent at most four. Every lift of every
bad element has order dividing four. If a lift x of I_base satisfies
[x^4] not in D, then x has order eight, since x^2 belongs to the kernel.

## Computation and certificates

Run:

    python3 Lucchini/Research/crown_local_lattice.py

The positive-generator Cayley multigraph is a covering of the bouquet
of three circles. Its integral cycle group identifies with R_ab.
A breadth-first spanning tree gives the fundamental-cycle basis indexed
by non-tree edges. In these coordinates the norm is computed by the sum
of four left translates of a cycle. The chain for t_q^4 is the sum of
four translates of the tree path to q. Signed edge incidences are
computed exactly modulo four, not in floating point.

The code performs elimination with two binary bitplanes for coefficients
in Z/4. Unit pivots generate the image modulo two. Their doubles and
all remaining even rows generate the intersection with 2A.
The resulting kernel ranks are as follows (r is the unit rank, s the
binary rank of the even intersection, and n is the rank of A):

| Q_i order | n | nonidentity bad elements | r | s | A/D |
|---:|---:|---:|---:|---:|---|
| 32 | 65 | 25 | 41 | 64 | C4 x C2^23 |
| 96 | 193 | 57 | 165 | 190 | C4^3 x C2^25 |
| 192 | 385 | 51 | 268 | 371 | C4^14 x C2^103 |

In every case, [x^4] is nonzero in A/D. More importantly, the
nonmembership is independently checked against the input relations:
the script constructs a Z/4-linear functional with value 2 on [x^4]
and value 0 on every listed generator of D, then checks each of those
equalities by direct bit-count arithmetic. This certificate does not
depend on trusting the rank calculation. It proves the claimed local
existence, conditional only on the covering-graph identification
explained above. The kernels in the table give extensions of orders
2^30, 3*2^36, and 3*2^137, respectively.

These are not counterexamples to the target. They have smaller quotient
than Q and do not contain the full SL_2(F4) complement. They show that
these particular local fourth-power constraints, even including a
nontrivial odd-order complement, cannot on their own force the
full-rank base lift to have order at most four. An actual global
counterexample requires the full crown and compatibility of the
conjugation action. Local survival gives no implication of global
survival. In particular the dual linear functionals are not asserted
to be Q-invariant or to extend from the subgroups to Q.

## Verification

The Python calculation and direct dual checks passed locally for all
three cases (about 1.5 seconds in the container). Lean/lake and GAP were
unavailable and direct GitHub DNS/clone access was unavailable, so no
Lean theorem or full repository test is claimed. This draft is for
independent mathematical and computational review.

## Next decisive test

Compute membership of the full-rank fourth power in the full crown
relation-module quotient over Z/4, as in #18/#19, or establish a
local-to-global obstruction using the overlapping subgroup restrictions.
Separate ongoing full-Sylow and global dual-cochain computations are
tracked on issue #3. Neither global membership nor nonmembership is
settled by this note.
