# Selective order-eight extensions: split obstruction and nonsplit local construction

Refs #2, #3, #1. Role: refutation research, exploration. Base d73e3f10c7168f411251eb80bc45a81a1581c8a4. No selected proof route, graph or target changes. Exact Python computations, not Lean verified.

## Setup and relevance to the target

Let D=F4, V=D^2, H=SL2(D) (isomorphic to A5), W=V⊕V and Q=W⋊H. By Lemma 3.1 and Proposition 3.2 of Detomi–Lucchini–Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, arXiv:1410.7569, published JPAA 219 (2015), Q requires three generators. A rank-full w=(u,v) generates W as H-module (the natural module has endomorphism ring D). Define a central extension P of W on triples (u,v,c), with multiplication

    (u,v,c)(u',v',c')=(u+u',v+v',c+c'+f(det(u,v'))),

where f is either the trace D→F2 or the identity D→D, with additive central coordinate C. Bilinearity proves associativity, and the determinant is H-invariant, so H acts on P on the two vector coordinates. Let E=P⋊H. The square of (u,v,c) has central coordinate f(det(u,v)), and order-four elements of P therefore have rank-full image in W. For h an involution of H, (wh)^2 lies over (1+h)w, whose two coordinates lie on one D-line. Consequently (wh)^4=1. The 2-part of exp E is 4. Call order-four elements of E outside P bad, and order-four elements in P good.

If a finite extension G→E by an elementary abelian 2-group has (i) all lifts of all bad elements of order at most four and (ii) a lift of a good element of order eight, then it is a counterexample to 20.49. Indeed exp G=8·3·5 (odd prime parts unchanged; every 2-element has order ≤8). A subgroup of this exponent contains an order-eight element, whose image in Q is rank-full in W by (i) and (ii)'s setup (any order-eight element must project to order four). Its image in H contains elements of orders 3 and 5, hence is all A5 (no proper subgroup has order divisible by 15). Its intersection with W is H-invariant and contains a rank-full vector, so its image in Q is Q. Since d(Q)=3, no such subgroup is two-generated. This is a sufficient counterexample construction, not a claim that (i) and (ii) hold globally.

## 1. All split elementary abelian extensions of these E fail the construction

For an F2[E]-module M, in M⋊E one has

    (m,g)^4=((1+g+g^2+g^3)m,1)

whenever g has order four. Write N_g=1+g+g²+g³ in the group algebra. Fix h=(1 1;0 1), and L=P⋊<h>. It suffices to prove for each good g that N_g belongs to the right ideal (equivalently the F2-linear span of N_b x for b bad in L, x in L) in F2[L]. Then if all bad lifts have order at most four, all N_b annihilate M, and so does each N_g. No order-eight lift is possible.

The exact bit-vector Gaussian elimination in Lucchini/Research/selective_order_eight.py establishes this membership for every good g, for both f choices. The input rows are exactly the sums of the four points of each left-multiplication orbit of b of length four; all orbits have length four. Such an orbit has two points in P, so enumerate x∈P with x < b²x in the integer encoding. The row is N_b x. All operations are in F2, not numerical approximations.

Python 3.13.5 output (timings omitted):

| f | |P| | |L| | bad | good | rows | rank | good norms outside span |
|---|---:|---:|---:|---:|---:|---:|---:|
| trace | 512 | 1024 | 480 | 240 | 122880 | 976 | 0 |
| identity | 1024 | 2048 | 960 | 720 | 491520 | 1998 | 0 |

This proves a computationally checkable universal assertion over modules of arbitrary finite dimension, not a sample of modules. It also shows in any nonsplit elementary abelian extension satisfying (i), all lifts of any one good element have the same fourth power: the change of lift by an element of the kernel changes its fourth power by N_g applied to that element, which is zero. A nonzero fourth power, if any, must come from the extension class.

## 2. Nonsplit local extensions DO exist: a universal relation-module calculation

For f=trace, the same single-involution condition is not sufficient to exclude nonsplit extensions. Here is an exact construction, with no search over module dimensions.

Choose the five generators of L used by the script: (0,1),(0,t) in each of the two V copies and h. All have order two in L. The BFS in the script checks that these generate L. Let F be free on these generators, R=ker(F→L), and A=R/[R,R]R². This is an elementary abelian 2-group of dimension 1+(5−1)|L|=4097 by the Schreier formula. Conjugation makes A an L-module. Identify A with the binary cycle space of the labeled directed Cayley graph of L: the edge (x,j) goes from x to x*s_j. Opposite positive-generator edges are distinct because the corresponding free generator has not been made an involution in F. The identification follows from the covering graph of the bouquet of five circles; equivalently, fundamental cycles from a spanning tree give a Schreier basis.

For each b∈L outside P of order four choose a positive word w_b mapping to b (BFS). Let B be the submodule of A spanned by the cycles w_b^4 and all their L-translates. Since the four repetitions give a loop invariant under shifting the start by b, it suffices to enumerate starting vertices x∈P, x < x*b². These are right multiplication orbits, distinct from the left-multiplication orbits used in section 1. Killing B makes the distinguished lift of every bad b have fourth power 1. To force the same for ALL lifts, also kill the submodule of A/B generated by N_b(A/B) for every bad b. Call this submodule J. It suffices to take bad conjugacy representatives and close under L, since N_{xbx^-1}=x N_b x^-1. In the resulting quotient of F/[R,R]R², every lift of every bad b has order at most four. All elements of L of order at most two automatically have lifts of order at most four.

The script Lucchini/Research/selective_order_eight_relations.py computes B in the edge-space, uses fundamental cycles to find a basis of A/B, computes the left translation action on that quotient, then kills the norm images. It checks whether each distinguished good fourth-power loop survives in (A/B)/J. Exact output from Python 3.13.5:

    rank B = 3900
    dim A/B = 197
    bad conjugacy classes in L = 15
    rank J = 2
    remaining dimension = 195
    good fourth-power loops surviving = 240 of 240

Thus a finite extension of L by an elementary abelian 2-group of dimension 195 exists in which all bad lifts have order at most four and all good lifts have order eight (the latter uses section 1 for lift-independence). Its order is 2^(10+195)=2^205. It is necessarily nonsplit. This is a local 2-group, NOT a counterexample to 20.49; it does not include the full SL2(4) action. The calculation specifically refutes the possible auxiliary assertion that the single-involution restrictions alone forbid selective order eight.

## 3. Exact remaining global construction problem

Repeat section 2 with E in place of L, choosing generators of E, and impose the fourth-power loops and norm images for ALL bad elements of E. This yields a finite universal elementary abelian extension for the specified generator lifts. If even one good fourth-power loop survives, the resulting group is a counterexample by the argument in the setup. Conversely if all die, no extension by an elementary abelian kernel satisfying (i) and (ii) exists: any such extension restricts to the subgroup generated by chosen lifts of generators of E, and the map from the free group factors through the universal quotient; all good fourth powers are lift-independent by section 1. The E calculation has not been completed. Local survival cannot be assumed to imply global survival. In particular imposing H-compatibility could kill the local good classes. The first unresolved goal is to determine the global relation-module quotient (or an explicit H-compatible cocycle detecting one good fourth power). For computational efficiency the next attempt should exploit conjugacy orbit representatives and module decomposition under the odd-order subgroups of H, rather than enumerate all large group extensions.

## Reproducibility and verification

    python3 Lucchini/Research/selective_order_eight.py
    python3 Lucchini/Research/selective_order_eight_relations.py

Exact calculations completed locally with Python 3.13.5 (about 2 and 12 seconds for split tests, 26 seconds for the trace local relation test). No GAP search performed, no SmallGroups coverage asserted. The optional identity-center relation-module case was not completed; no result asserted. Lean/Lake/GAP absent; local git clone unavailable (DNS failure). Therefore lake exe cache get, Python repository test suite, and scripts/verify.py were not run. AGENTS.md on current main explicitly permits a draft PR for unverified research. The next verification commands in a configured checkout are the two Python commands above, lake exe cache get, python3 -m unittest discover -s tests, and python3 scripts/verify.py. Independent mathematical review is needed; the normal Lean verifier alone cannot validate the prose/finite calculation. No change to Target, Result, graph, or STATUS.
