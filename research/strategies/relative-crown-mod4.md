# Relative relation modules: a local witness and a finite global decision problem

Refs #3 and #1; role: mathematical research, exploration. No selected route is asserted. The arguments below are paper proof candidates with an independently executable finite certificate; no Lean declaration is claimed.

## 1. A concrete crown and the desired extension

Let D=GF(4), V=D^2 (column vectors), W=V^2 (two columns of a 2x2 matrix), H=SL_2(D), Q=W⋊H with diagonal left action. This is the crown example in Detomi–Lucchini–Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, Lemma 3.1 and its following examples (https://arxiv.org/abs/1410.7569). Write P=W⋊U where U consists of the four upper unitriangular matrices, a Sylow 2-subgroup of Q. The orders are |P|=1024 and |Q|=15360.

For S=P or Q define bad(S) as the union of:
- elements (w,1) with det(w)=0 (including 1);
- elements (w,h) with h a nonidentity involution.

Define good(S) to be the elements (w,1) with det(w)≠0. These sets partition the 2-elements of S, are conjugacy invariant, and bad elements have order dividing 4. Good elements have order 2. The sizes are (bad,good)=(844,180) in P and (3916,180) in Q. For m=2^b, b≥2, seek an extension E→S with abelian kernel K of exponent dividing m such that every lift of every bad element has mth power 1, but some lift of a good element has mth power different from 1.

**Global sufficiency.** Such an extension over Q would refute 20.49, even if E is not exponent-minimal. Its exponent is 30m: every 2-element has order dividing 2m, and the good witness has order 2m since its square is in K. Odd prime parts are exactly 3 and 5 (a normal 2-kernel preserves odd Sylow groups under projection). If B≤E has the full exponent, B contains pure 2-, 3-, 5-elements of orders 2m,3,5 respectively. The image of the first is a full-rank element of W. The other two project to elements of orders 3,5 in H: W is a 2-group. Those two generate H, since H≅A5 (faithful action on the five lines of V, order 60) has no proper subgroup with order divisible by 15. Indeed order 30 is excluded by simplicity, and a group of order 15 is cyclic by the Sylow counts, whereas A5 has no element of order 15. Therefore the image of B contains the H-orbit of the full-rank w, since conjugation on W factors through H. Its F2-span is all of W: the F2-algebra spanned by H contains all elementary matrices over D, by subtracting identity from upper/lower transvections and multiplying; thus it is Mat_2(D), and multiplication of an invertible w by this algebra produces W. So B surjects onto Q.

For completeness, d(Q)≥3 can be proved without importing a generation formula. Let B0(v,x)=det(v,x), q0(x)=x1*x2. There is a unique c(g)∈V with q0(g^{-1}x)-q0(x)=B0(c(g),x)^2 for all x; for g=(a,b;c,d), c(g)=(sqrt(ab),sqrt(cd)). The identity for gh gives c(gh)=c(g)+g c(h). This is not an inner cocycle: on g=(1,t;0,1) its first coordinate is sqrt(t), whereas an inner cocycle has first coordinate t*z2, impossible simultaneously at t=1,2. The inner cocycles have D-dimension 2 (V^H=0), so Z^1(H,V) has D-dimension at least 3. If two elements of Q generated Q, their projections h1,h2 would generate H. Evaluation of cocycles at (h1,h2) is injective, hence V^2 modulo the evaluation space has D-dimension at most 1. The two pairs of V-coordinates of the proposed generators are therefore linearly dependent modulo this space. Some nonzero D-linear combination of the crown coordinates sends both generators into the graph of one cocycle in V⋊H. The combination map Q→V⋊H is surjective, but this graph is proper, a contradiction. Thus an exponent-attaining B cannot be 2-generated.

**Necessity for the abelian-kernel case of the existing crown route.** Suppose G is a smallest counterexample with a quotient Q and abelian 2-group kernel K. Such G is exponent-minimal. Every proper p-power-index subgroup for p=2 contains Sylow subgroups for all odd primes, hence contains no element of maximum 2-power order. The preimage of V⋊H in one crown coordinate has 2-power index and surjects onto a group of exponent 60=exp(Q), so the 2-part of exp(G) is 2m≥8. Each bad q is contained in a proper subgroup of Q of index |V|: choose a nonzero linear combination of the two columns of w in (h-1)V. This is possible because w is rank deficient when h=1, and dim_D V/(h-1)V=1 for nonidentity involutions. Under the surjective coordinate-combination map Q→V⋊H the element lies in a conjugate of H (choose z with combined column (h-1)z). Its preimage in G has proper 2-power index. Thus every lift of bad q has order dividing m (it is a 2-element as K is a 2-group). K is contained in the preimage of H and has exponent dividing m. A maximum 2-element must map to good, its square belongs to K and has order m, so exp(K)=m. No assumption on splitting or the action on K is needed. This necessity is conditional on the specified quotient and abelian 2-kernel; it does not assert that all smallest counterexamples have this quotient or kernel.

## 2. A universal finite test, independent of the kernel exponent

Fix an epimorphism F→S from a finite-rank free group, R its kernel, and write A=R/[R,R] additively. A is free abelian of rank 1+|S|(d-1), where d is the number of free generators (Schreier). The group F/[R,R]R^m has abelian kernel A/mA and finite order. Conjugation gives the S-module action on A. Choose a word s(q) for each q.

Let J_m be the S-submodule of A/mA generated by
- the vectors s(q)^m, q∈bad(S);
- N_m(q)A/mA, where N_m(q)=1+q+...+q^(m-1), q∈bad(S).

The quotient E_m=(F/[R,R]R^m)/J_m is a genuine finite extension of S. Indeed all these generators lie in its kernel. The power formula (r s(q))^m=N_m(q)r+s(q)^m in the abelian kernel proves that all bad lifts have mth power 1, and that these are exactly the relations required in the universal extension.

The forbidden order-2 elements generate S: rank-one translations generate W, and pure involutions generate U or H. Their norm relations imply (m/2)(1+q)=0 on the remaining kernel, so conjugation is trivial on (m/2)K. In particular N_m(w)=0 for every good w of order 2; its mth power does not depend on the lift. This also holds in any extension satisfying the bad conditions. Consequently E_m has a good witness iff any extension of the required type does: map F to that extension by arbitrary lifts of the chosen generators, then use lift independence to preserve the good witness.

Crucially, **the single mod-4 test decides all m=2^b≥4**. The map A/4A→A/mA given by multiplication by m/4 is injective because A is free abelian. All bad and good q have q^4=1. Their canonical mth powers are (m/4) times their fourth powers, and N_m(q)=(m/4)N_4(q). Hence J_m is exactly the image of J_4 under that injective map, including its S-translates. Membership of any good canonical mth power in J_m is equivalent to membership of its fourth power in J_4.

For Q, one nonzero good fourth power in A/4A divided by J_4 therefore yields a counterexample to 20.49 of exponent 120. If all good fourth powers vanish, it excludes the entire abelian 2-kernel case over this particular Q, for every kernel exponent, not the general conjecture. This is the first unresolved mathematical/computational obligation of this route.

## 3. Cayley graph solver and independent certificate

Use directed edges (v,j):v→v*g_j for a fixed generating list of S. An inverse traversal contributes minus its edge. Integral 1-cycles identify with A by the covering graph of the bouquet of d circles, and translation of vertices on the left is the S-action. A spanning tree gives the fundamental cycle basis; projection onto the nontree edges is an isomorphism of abelian groups. For a word path p_q from 1 to q, its fourth power corresponds to sum_{i=0}^3 q^i p_q. On cycles the same sum represents N_4(q). Thus the test is exact linear algebra over Z/4 (not a heuristic about orders).

The solver builds a small S-module generating set of the cycle module by mod-2 orbit closure. Generation modulo 2 suffices over Z/4 because if M/L=2(M/L), then M/L=4(M/L)=0. For every bad q, use the norm of each of these module generators and the canonical fourth-power chain, and close under the S-action. It is necessary to process all bad q for the norm generators, not merely conjugacy representatives: N_q(a r)=a N_{a^{-1}qa}(r). Two bit planes represent coefficients mod 4; Gaussian elimination on odd pivots and the remaining even vectors computes membership exactly. A nonzero even target gives a Z/4 character annihilating J_4 and detecting that target.

The stored certificate can be checked without trusting that elimination. Give weights λ_j(v) in Z/4 to the directed edges. For each forbidden q verify that the cochain sum_{i=0}^3 λ_j(q^i v) is a gradient of a potential f_q with f_q(q)=f_q(1). For a good q verify that the sum along its fourth-power path is 2. These tests suffice directly: take M=(Z/4)^S with action (a·f)(t)=f(ta), and generate E≤M⋊S by (λ_j,g_j). E projects onto S with abelian exponent-dividing-4 kernel. The function component of a word at t is the weighted path starting at t. For any word projecting to a bad q its fourth power at coordinate 1 is f_q(q)-f_q(1)=0; conjugating by a lift of each t shows its fourth power vanishes at coordinate t too, because bad(S) is conjugacy invariant. The good canonical fourth power at coordinate 1 is 2, giving an element of order 8. This construction does not require a claim about the ranks of the solver.

## 4. Results and limitations

Python 3.13.5, standard library certificate checker:
    python3 Lucchini/Research/relative_crown.py

Output: verified 1024 quotient elements; 844 forbidden norm gradients and powers; 120 of 180 good canonical powers nonzero; witness (0, 1, 1, 0, 0). Coordinates are the two columns (0,1),(1,0) and h=1. The 6144 mod-4 edge weights are stored compressed in the script. The checker ran in 2.72 s, peak RSS 97672 KiB, and independently a vectorized checker gave the same result.

This proves the local existence claim over the whole Sylow P, including all three nonidentity transvections and every bad coset, not just over the abelian base. It refutes a local-only abelian-kernel exclusion. By Section 2 it also supplies local extensions for every m≥4. It is not a counterexample to 20.49 because P is a 2-group and we have not extended to Q.

Full local solver command:
    python3 Lucchini/Research/relative_crown.py --solve-local --output /tmp/local-cert.txt

Computed rank of cycle module 5121, 21 module generators, 4764 odd pivots and 5115 even pivots, 77842 row insertions attempted; all 180 good canonical fourth powers survived in the universal quotient. Only the 120 detected by the stored independent certificate are needed for the stated local counterexample.

Global command:
    python3 -u Lucchini/Research/relative_crown.py --solve-global --output /tmp/global-cert.txt

The full Q run reached 30721 cycle dimensions, 12 module generators, then was stopped after roughly 12 minutes of CPU time during early orbit closure; no global membership result was obtained. If it succeeds, independently run:
    python3 Lucchini/Research/relative_crown.py --verify-global /tmp/global-cert.txt

Smaller exploratory constructions (projecting the regular edge module to cosets of H or its Borel subgroup; inducing the one local certificate via the 15 Sylow cosets, with and without restricting to the subgroup generated by three canonical lifts) killed all 180 good fourth powers in those particular quotients. These computations are not evidence of vanishing in the universal module. In particular extra independent kernel coordinates in an induced extension can create additional forbidden powers. See also the explicit affine-quadratic obstruction in research/failures/relative-crown-local-obstruction.md.

The next computational step is to accelerate the exact global test by exploiting the already established centrality of 2K, or by optimized bitset elimination with separately checkable linear combination certificates for killed targets. A global nonzero character would suffice to construct a finite counterexample by Section 3; a global zero result would need independently checkable membership evidence for the 180 targets. There is no need to enumerate enormous extension groups.

Lean/Lake/Elan unavailable; local git DNS failed. Repository tests and verify.py not run. First mathematical unresolved goal: global membership of the good fourth-power cycles in J_4. The next Lean handoff is to formalize the graph/power criterion and global sufficiency, then validate a global certificate if found. Target and active_route unchanged. No final result asserted.
