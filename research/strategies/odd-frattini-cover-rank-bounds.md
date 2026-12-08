# Odd Frattini covers over A5: rank bounds and a nontrivial cover

Mathematical research, exploration; refs #3, #1, #37 and #20, graph node target (no selected route). Paper proof candidate; no Lean verification. This addresses the odd-kernel obstruction from #37, not the class-two calculation in #54.

## 1. Statement

Fix Q=W semidirect H, W=(F4^2)^2 and H=SL2(4)=A5, and p=2. Let G be a least-order local obstruction in the sense of #37: a finite epimorphism pi:G->Q for which every proper subgroup of Q of 2-power index has preimage with strictly smaller largest 2-element order than G. Minimization may also fix that largest order. Use the structural conclusions of #37 (conditional on its independent review):

    P=O_2(G), pi(P)=W, T=G/P,
    A=pi^-1(W)/P <= Phi(T), A nilpotent of odd order,
    T/A=A5, T acts faithfully on U=P/Phi(P).

Then if 3 divides |A|, dim_F2 U >=18 and |G| >= 5,096,079,360. If 5 divides |A|, dim_F2 U >=24 and |G| >= 503,316,480,000. No other primes divide A. These are bounds on the odd-Frattini-kernel branch of the fixed-Q local minimization, not on all possible counterexamples.

## 2. An odd Sylow factor of A needs a nontrivial A5 module

Write R=O_r(A) for a nontrivial Sylow r-subgroup of A. Since A is nilpotent, R is characteristic in A and normal in T. If r does not divide 60 then R is a normal Hall subgroup of T; Schur-Zassenhaus supplies a proper complement, contradicting R <= Phi(T). Thus r=3 or 5.

The nonzero elementary abelian group R/Phi(R) is an F_r H-module, because A acts trivially (its other Sylow factors commute with R). It cannot have a trivial one-dimensional quotient. Otherwise quotient T by the kernel of that quotient on R, together with the other Sylow factors of A. This gives a central extension X of A5 by C_r in which C_r is still Frattini-contained: a proper supplement downstairs would pull back to a proper supplement of A in T.

Such a central extension necessarily splits for r=3,5. In A5 choose an order-r element s and an element conjugating s to s^-1 (for r=3 use (123) and (23)(45); for r=5 use (12345) and (25)(34)). If t lifts s, z generates the central kernel, then a lift of the inverter conjugates t to t^-1 z^j. Its action on the central element t^r gives t^r=t^-r, so t^r=1 since r is odd. Consequently a Sylow r-subgroup D of X is C_r x C_r. The ordinary group transfer X->D (D abelian) sends the central z to z^[X:D]: each transfer cycle contributes z to its appropriate power, or directly use a right transversal and centrality. The index is prime to r, so composing with a linear functional D-><z> and rescaling gives a retraction X-><z>. Its kernel is a complement, contradiction.

Thus a simple quotient of R/Phi(R) is a nontrivial irreducible H-module. Since H is simple the action on that quotient is faithful. For r=3 there is no embedding A5 into GL_j(3) for j<=3 because 5 does not divide |GL_3(3)|. For r=5 there is no embedding into GL_2(5): perfection puts the image in SL_2(5), whose only involution is -I, while A5 has 15. Hence

    d(R)=dim R/Phi(R) >=4 (r=3), >=3 (r=5).

In particular |R|>=81 or >=125 respectively.

## 3. Faithful nonfixed F2 directions

Since |R| is odd, averaging yields a T-invariant direct sum U=C_U(R) plus L=[U,R]. Here R is normal in T and acts faithfully on L (it acts trivially on the first summand and T acts faithfully on U). The map U->W is onto because W is elementary abelian; R acts trivially on W. Averaging lifts shows C_U(R)->W is onto, hence dim C_U(R)>=8.

For r=3, suppose dim L<=9. Embed R into GL_9(2) by adding trivial dimensions. Its 3-part has order 3^5 by the product formula for GL. An explicit Sylow 3-subgroup S is C3^4 semidirect C3: four independent cyclic order-three blocks on four 2-spaces and a cyclic permutation of the first three blocks, with the ninth direction fixed. Its abelianization has rank 3, since the permutation differences span dimension two in the base. If |R|=3^5 then R is a Sylow subgroup and has d(R)=3, impossible. Otherwise |R|=3^4 and d(R)>=4 force R=C3^4.

For r=5, suppose dim L<=15. The 5-part of GL_15(2) has order 5^3, again by the product formula. Thus |R|=5^3 and d(R)>=3 force R=C5^3.

In both cases R is now elementary abelian. The F2 irreducible constituents of L correspond to Frobenius orbits of nontrivial linear characters of R over the splitting field; each has dimension ord_r(2), which is 2 or 4 respectively. This follows by simultaneously diagonalizing the commuting order-r matrices over the finite splitting field, then descending the eigenspaces along Frobenius. The number of distinct nontrivial constituent types is at most floor(dim L/ord_r(2)), at most 4 for r=3 and 3 for r=5. Conjugation by T permutes these types, and because A is nilpotent and R abelian this permutation factors through A5. Simplicity and |S_4|<60 imply every type is fixed. Its character kernel is therefore H-invariant, and H acts trivially on the cyclic quotient R/ker(chi), because Aut(C_r) is abelian and H perfect. Faithfulness on L says the intersection of the character kernels is zero. It follows that H acts trivially on R, contradicting Section 2. Therefore dim L>=10 for r=3, >=16 for r=5, giving dim U>=18 or >=24.

## 4. Convert ranks into order bounds

For clarity the maximal 2-order is attained inside P even for the local obstruction definition (not just global exponent-minimality). For any bad 2-element (w,h) of Q, where h!=1 or det(w)=0, the two columns of w are dependent modulo (h-1)V (dimension one for h a nonidentity involution). Choose a nonzero F4-linear coordinate combination f:W->V with f(w) in (h-1)V. The surjection Q->V semidirect H induced by f sends the bad element into a conjugate of H. Its preimage is a proper subgroup of index 16. Thus a maximal witness cannot map to a bad element by the local condition. There exist bad elements of order 4: use a nonidentity involution h and a first-column w with (h-1)w !=0. Such an element lifts to a 2-element of order at least 4. Therefore E_2(G)>=8 and a maximal witness x has good image in W. Being a 2-element in pi^-1(W), x belongs to its normal Sylow P. Now x^2 belongs to Phi(P) and has order at least 4. Consequently |P|>=4*2^dim U. As |G|=|P|*|A|*60 the displayed bounds follow.

## 5. Why the abstract Frattini condition cannot force A=1

There really are nontrivial odd Frattini covers of A5. Take X=SL_2(Z/25)/{+I,-I} and reduction X->PSL_2(F5)=A5. Reduction is onto (elementary matrices lift, or adjust a unit cofactor of any lift to correct its determinant). Its kernel is the additive trace-zero matrix space sl_2(F5) of order 125, using unique representatives I+5B. The action is the adjoint action of A5. It is irreducible: a subspace invariant under conjugation by I+sE and I+sF is stable under ad E and ad F by subtracting the conjugates for s=1,-1 and dividing by 2. Thus it is stable under ad [E,F]; the latter has distinct eigenvalues 0,2,-2 on the standard basis. Any nonzero invariant subspace contains one basis vector and the brackets with E,F generate all three. The elementary abelian kernel is therefore minimal normal.

The extension does not split. Let N=E_12 and u=I+N. Any determinant-one lift of u has form u+5B modulo 25. Expanding its fifth power modulo 25 leaves u^5+5 times the sum of u^i B u^(4-i), i=0,...,4. Modulo 5 that sum is zero: u^i=I+iN, and the sums of 1, i, 4-i, i(4-i) vanish in F5. Thus every such lift has fifth power I+5N, not +/-I, and order 25 in X. Every lift in X of the image of u can be represented by a matrix reducing to u by choosing its sign. So a complement to the kernel is impossible. Since the kernel is minimal normal abelian, any proper supplement would intersect it trivially (intersection is normal under supplement and kernel), and be a complement. Hence the kernel lies in Phi(X).

This cover admits faithful F2 representations, e.g. its regular permutation module. Taking U=W plus that regular module and G=U semidirect X gives all the abstract structural properties in Section 1: A acts trivially on the W quotient, action on U is faithful, O_2(X)=1, so O_2(G)=U; and C_G(U)=U. This is NOT a local obstruction: U is elementary abelian, so no maximal good witness of order >=8. It refutes only the shortcut that the abstract Frattini and faithful-module conditions of #37 alone force A=1. Any proof of A=1 must use the selective power conditions or other additional structure.

## 6. Checks and handoff

Python 3.13.5 exact checks: GL valuations, 125 determinant-one lifts of u modulo 25, all 124 nonzero adjoint vectors against all 120 SL2(F5) matrices (orbit span rank three), all 81 base vectors for the 3-Sylow abelianization, and integer bounds. Run python3 Lucchini/Research/odd_frattini_cover_check.py. No GAP group-library search or enumeration of candidate G. Lean/Lake/GAP absent; git ls-remote failed DNS. Cache, repo unit tests, verify.py not run. Target, Result, graph, active route unchanged. Independent review required (#5). Next: exploit the selective fourth-power constraints on nonfixed directions [U,R] (or show the maximal witness survives restricting to the R-fixed directions); otherwise analyze the A=1 nonabelian 2-kernel case of #54. Run lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py in configured checkout.
