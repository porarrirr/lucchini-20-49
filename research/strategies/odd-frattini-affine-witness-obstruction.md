# Affine witness obstructions in odd Frattini covers

Mathematical research, refs #3, #1, #37, #32 and #60; graph node target, exploration. The goal is to sharpen the residual odd-kernel branch without restricting the nilpotency class or exponent of the p-core. No selected route or formal dependency is claimed.

## 1. Setting and minimality

Let Q=W⋊H be an abelian crown in characteristic p, W elementary abelian, and pi:G→Q a finite surjection satisfying the local obstruction condition (L) of #37: E_p(pi^{-1}(B))<E_p(G) for every proper subgroup B<Q of p-power index, where E_p is the maximal p-element order. Assume G is of least order among such obstructions at fixed Q,p,E_p(G). Assume the structural conclusions of #37: P=O_p(G) maps onto W, T=G/P, A=ker(T→H) is a normal p'-group (indeed A≤Phi(T)), and T acts faithfully on V=P/Phi(P). The affine lemma below needs neither faithfulness nor the Frattini condition; it only needs normal P mapping onto W and normal p'-group A in T.

Any subgroup J≤G mapping onto Q and containing even one p-element of order E_p(G) must equal G: otherwise the restriction pi|J is a strictly smaller obstruction at the same fixed E_p, since every inverse image in J is a subgroup of the corresponding one in G. This also holds for the stronger selective forbidden-fiber version of (L).

Write V additively. The surjection P→W factors through V since W is elementary abelian. Its induced map is T-equivariant, where A acts trivially on W. The central idempotent e_A=|A|^{-1} sum_{a in A} a in F_p[T] gives the T-stable decomposition

    V=V_0 ⊕ V_1, V_0=e_A V=V^A, V_1=(1-e_A)V=[V,A].

Then V_0 maps onto W, V_1 maps to zero. Every T-module quotient U of V_1 satisfies U^A=0 (e_A acts as zero). In particular, if A is nontrivial and T acts faithfully on V, V_1 is nonzero.

## 2. Canonical split quotient

Let E=G/Phi(P) and E_1=E/V_0. It is an extension of T by V_1. Let R be the inverse image of A in E_1. By Schur–Zassenhaus, R has a Hall p'-complement A_0 to V_1 and all such complements are conjugate by V_1 (the normal Hall subgroup is solvable). For g in E_1, A_0^g is another such complement because R is normal. Thus E_1=V_1 N_{E_1}(A_0). Furthermore N_{E_1}(A_0)∩V_1=C_{V_1}(A_0)=0: an element of V_1 normalizing A_0 commutes with A_0 since both it and its conjugate have the same image in A, and A_0 injects into A. The fixed space vanishes by construction. Hence

    E_1 ≅ V_1 ⋊ T.

Any complement to V_1 has a normal subgroup projecting isomorphically to A; this is another Hall p'-complement of R, hence conjugate to A_0 by V_1. Its full complement then lies in N_{E_1}(A_0), so equals that normalizer by order. Consequently the splitting is unique up to V_1-conjugacy. This argument also works for every T-module quotient U of V_1.

## 3. Main affine witness condition

Fix ANY p-element x in G of order E_p(G). In the split quotient E_1 write its image as (v,t), v in V_1, t in T. For every nonzero T-module quotient f:V_1→U, the affine transformation

    z ↦ f(v)+t z    on U

has NO fixed point. Equivalently f(v) does not belong to (t-1)U.

Proof: if f(v)=(1-t)z, then (f(v),t) belongs to the conjugate by (z,1) of the complement {0}⋊T of U⋊T. Let J be the inverse image of that complement under G→E_1→U⋊T. Since U is nonzero, J is proper. It contains x, projects onto T, and contains the full inverse image in P of V_0 (which maps onto W). Therefore pi(J)=Q, contradicting Section 1. The same argument shows it suffices to check simple nonzero T-quotients U: if a fixed point exists in any nonzero quotient, it survives in a simple quotient thereof. The condition is independent of the chosen splitting because conjugation by a vector changes v only by an element of (t-1)V_1. QED.

In particular v+(t-1)z generates V_1 as an F_p[T]-module for EVERY z in V_1. Otherwise quotienting by its proper generated submodule gives a nonzero quotient in which the affine action has a fixed point. Thus V_1 is cyclic. More precisely V_1 is a quotient of the left regular module F_p[T](1-e_A), by evaluation at v. Consequently

    dim_Fp V_1 ≤ |T| - |T/A|.

This is an upper bound in addition to the lower bounds in #60, and does not depend on the class of P or of K.

## 4. Sharp head multiplicity test

Let U be any simple constituent of the head V_1/rad_T(V_1), with multiplicity e>0 there. Put D=End_T(U), a finite field by Schur's lemma and Wedderburn's little theorem. Choose a quotient V_1→U^e and let (u_1,...,u_e) be the image of v. The operator t commutes with D. Every nonzero T-linear map U^e→U is a row of coefficients in D, not all zero, and is surjective. Section 3 says that every such row applied to the tuple is outside (t-1)U. Hence the e classes

    u_i + (t-1)U

are D-linearly independent in U/(t-1)U. In particular

    e ≤ dim_D U/(t-1)U = dim_D C_U(t).

This applies simultaneously to every maximal p-order witness x, with its own t. If x lies in P (e.g. a socle witness), t=1 and every head projection of v must be a generating tuple over D. For a general x and t of order p^k, the right-hand side is the number of Jordan blocks of t on U over D. Thus even a cyclic module with multiplicity ≤dim_D U can be excluded by a witness outside P having too few Jordan blocks.

A second conditional obstruction: if x^{|t|} lies in Phi(P) and some simple quotient U of V_1 is free over D[<t>], this case is impossible. Indeed in U⋊T the power x^{|t|} has translation N_t f(v), where N_t=1+t+...+t^{|t|-1}; it must vanish under the stated hypothesis. For a free D[<t>]-module, ker N_t=(t-1)U (verify on a cyclic basis by summing coordinates). This violates Section 3. It is not asserted that x^{|t|} belongs to Phi(P) in all obstructions.

## 5. Relation to the remaining problem

This is a strict additional condition on the p'-Frattini-cover branch of #37/#32/#60, requiring all maximal witnesses, not just a chosen one, to generate the entire A-moving Frattini component and act fixed-point-freely on all its simple affine quotients. In particular when a proposed structure forces one maximal p-element to act with a fixed point on even one nonzero simple quotient, the odd-kernel branch descends to a smaller obstruction. No assertion that A=1 in general follows. The A=1 branch, higher p-core layers, arbitrary crown types and global conjecture remain unresolved. The lemma is conditional on the stated local minimization, not a property of every finite crown extension.

First mathematical obligation: for candidate odd Frattini covers T→H (starting with H=A5 and #60's r=3,5 cases), determine the possible head constituents and prove that the selective maximal-power conditions force at least one affine fixed point. The Jordan-block multiplicity inequality may rule out candidate modules before any expensive higher-layer computations. A complement argument alone does not force a witness into that complement, as shown already by the simple S3 affine module example: an involution acting on F2^2 and a translation outside (t-1)U give an affine element of order four without fixed points. Do not use an unconditional complement claim.

## 6. Verification and handoff

Exact Python 3.13.5 checks in Lucchini/Research/odd_frattini_affine_check.py: 336 configurations for S3=GL(2,2) on one to three copies of its natural module, all p-elements t; independently compare all simple quotient fixed points and the binary linear combination condition, and test the head bound. A further 84 configurations for C3 on one to three copies of its F4 natural one-dimensional module check the actual endomorphism field rather than F2. Both pass. These are scoped algebraic sanity checks, not a GAP group-library search or a test of the complete conjecture.

Lean/Lake/GAP not installed; git ls-remote failed DNS (Could not resolve host: github.com). Cache, repository tests and verifier not run. Paper proof candidate, independent review #5 required. No formal declaration, verified graph link, selected route, Target or Result change. Formalization should first prove the normalizer splitting lemma and then the proper-subgroup contradiction in Section 3.

Next commands on a configured checkout:
    python3 Lucchini/Research/odd_frattini_affine_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not close #1 or #3 or treat this as a verified result.
