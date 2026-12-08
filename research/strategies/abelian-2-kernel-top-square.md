# Abelian 2-kernels: top square and penultimate-layer obstruction

Issue #3, parent #1; mathematical research (exploration). Base main 5e19a3f589bed4d0ae6269dc0996408eebb905f8. Builds on [witness-rank reduction](https://github.com/porarrirr/lucchini-20-49/blob/2863e27be33b91227049643447468d09e65976fe/research/strategies/abelian-crown-exponent-deficit.md), [centralized-kernel exclusion](https://github.com/porarrirr/lucchini-20-49/blob/aa038da0c9ee6fd9b0833ffbe32b1be6efb2f4f2/research/strategies/crown-abelian-kernel-complete-exclusion.md), PR #8, and [Sylow power obstruction](https://github.com/porarrirr/lucchini-20-49/blob/e911cbcb3f4c7919ea1a33dea69bf9ff0ff29779/research/strategies/sylow-power-obstruction.md). Literature: Detomi–Lucchini–Roney-Dougal, arXiv:1410.7569 (CIG and minimal-exponent groups). Paper proof, independent review and Lean verification pending.

## Theorem candidate

Suppose G is exponent-minimal and has a critical abelian crown quotient pi:G -> W semidirect H, W=V^t, V faithful irreducible over F_2, D=End_H(V), t>=2, t<=r=dim_D V, and t+s>r with s=dim_D H^1(H,V)=1. Assume K=ker pi is an arbitrary finite abelian 2-group. No splitting, complete reducibility, or centrality assumed. Write exp(K)=2^k.

Then necessarily:

1. t=r=2, k>=2, and the action of W on L=2^(k-1)K is trivial.
2. In R=K/K[2^(k-2)] (exponent 4), set M=R[2], L'=2R (canonically isomorphic to L), and J=[W,M]=sum_{w in W}(alpha_w-1)M. There is a nonzero F_2-linear H-equivariant map f:D_det -> L' with image contained in J. Here D_det is the additive group of D with H acting by the determinant of its D-linear action on V.
3. Consequently, if K has no cyclic direct factor of order 2^(k-1), or W acts trivially on M, the extension is impossible. In particular all homocyclic abelian 2-kernels are excluded. Also all split extensions with abelian 2-kernel are excluded, even if its action is not completely reducible.
4. If H is perfect, J contains a nonzero H-fixed vector in L'. More generally the nonzero image f(D_det) is a semisimple H-submodule (det(H) has odd order).

## Proof

### A. Witness localization

Write 2^a for the 2-part of exp G. Every proper subgroup B of Q containing a conjugate of H has preimage realizing all odd prime-power parts of exp G: every odd-order element of Q is conjugate into H by coprime averaging on W. The preimage of a one-coordinate crown has this property and surjects onto a subgroup with exponent exp Q, because Q embeds subdirectly in (V semidirect H)^t. Hence v_2(exp G)>v_2(exp Q). Also s=1 implies H has even order (averaging would give H^1=0 otherwise). A nonidentity involution h acts nontrivially on V, so some (v,h) has order 4 in Q. Thus a>=3. The preimage of H contains K and loses the maximal 2-part, so exp K<=2^(a-1).

Every maximal 2-power witness x has image (v_1,...,v_t;h) with the v_i independent over D modulo (h-1)V: otherwise a nonzero D-linear coordinate combination of them equals (h-1)z, and the inverse image of the conjugate complement graph in V semidirect H is a proper subgroup containing x and realizing all odd prime-parts. Since s=1 gives t=r, this forces h=1 by faithfulness. The v_i are independent and the image of x has order 2. Hence x^2 belongs to K and has order 2^(a-1); k=a-1>=2.

More generally any lift y of any rank-deficient w=(v_i) in W belongs to the preimage of a proper subgroup containing H: take the kernel of a nonzero D-linear coordinate combination, semidirect H. Therefore y^(2^k)=1. This also covers all lifts b y, b in K, since K is a 2-group.

### B. A central top quotient despite noncentral kernel

Let P=pi^(-1)(W); P is a 2-group. Conjugation on abelian K factors through Q; write alpha_w for the action of w in W. For y projecting to rank-deficient w and b in K, in additive notation for K,

    (b y)^2 = b + alpha_w(b) + y^2.

Both y and b y have order dividing 2^k. Multiplying the equation by 2^(k-1) gives (1+alpha_w)2^(k-1)b=0. Thus alpha_w fixes L=2^(k-1)K pointwise. Rank-deficient vectors generate W (the individual coordinates do), so W fixes all of L. No assumption on the action on lower layers is made.

The characteristic quotient R=K/K[2^(k-2)] has exponent 4, and L'=2R is isomorphic to L by multiplication by 2^(k-2) on K, restricted as the resulting identification of the top layers. Explicitly 2r, represented by 2b, maps to 2^(k-1)b. Doubling identifies R/M with L', M=R[2]. W fixes R/M. Work in P' = P/K[2^(k-2)] with abelian kernel R; R/M is central in P'/M.

Define q:W -> L' by q(w)=2y^2, where y is any lift in P' and y^2 is interpreted additively in R. It is well-defined: a change by b in R changes it by 2(b+alpha_w(b))=0. It is the square map in the central elementary-abelian extension P'/M, transported by doubling R/M -> L'. Thus q is F_2-quadratic with alternating bilinear polar form

    B(u,v) = q(u+v)+q(u)+q(v) = 2[y,z] in L',

where y,z are lifts and the commutator convention is y z y^-1 z^-1. The sign has no effect after doubling. H acts equivariantly on q and B via conjugation on the extension. All rank-deficient w have q(w)=0; a maximal witness x gives q(pi(x))!=0.

If t>=3, express w as a sum of its t coordinate vectors. The square map is a sum of singleton q and pairwise B terms. Each singleton and each two-coordinate sum is rank deficient, so all these terms vanish. This contradicts existence of a maximal witness. Therefore t=r=2.

### C. Determinant rigidity

Write w=(v_1,v_2) in V direct sum V. Since q vanishes on each coordinate, q(v_1,v_2)=beta(v_1,v_2) with beta(v,z)=B((v,0),(0,z)) F_2-bilinear. Since q vanishes on all dependent pairs, beta(v,c v)=0 for all c in D. Taking c=1 and polarizing gives beta(v,z)=beta(z,v). Polarizing beta(v,c v)=0 gives beta(v,c z)=beta(c v,z). Hence beta is alternating and D-balanced, even though the codomain need not be a D-module. Fix a D-basis e1,e2 of V. Expansion gives beta(v,z)=f(det_D(v,z)), where f(d)=beta(e1,d e2), an additive F_2-linear map D -> L'. Since q is nonzero, f is nonzero. H-equivariance of q yields f(det(h)d)=h f(d). In particular f(D) is semisimple for H by Maschke applied to the odd cyclic group det(H).

For any fixed nonzero rank-one u=(a v,b v), as z ranges over rank-one vectors, B(u,z) ranges over all of f(D): choose v' independent of v and z=(c v',d v'), then B(u,z)=f((ad+bc)det(v,v')); (a,b) is nonzero so the coefficient ranges over D.

### D. The penultimate-layer obstruction

Let J=[W,M] as above. Define for u in W the F_2-linear map A_u:L'=R/M -> M/J by

    A_u(r+M)=(alpha_u-1)r + J,

using the doubling identification of R/M with L'. Well-defined since alpha_u fixes R/M and changes on M lie in J. The maps are additive in u: alpha_(u+v)=alpha_u alpha_v, and the extra term (alpha_u-1)(alpha_v-1)r is in J because (alpha_v-1)r belongs to M. Both source and target have exponent 2.

For rank-one u and rank-one v, choose lifts y,z in P' and put c=[y,z] in R. Since q(u)=0, y^2 belongs to M. The exact commutator identity in P' is

    [y^2,z] = alpha_u(c)+c = (1-alpha_v)y^2.

The right hand side belongs to J. Modulo J the left hand side is 2c+(alpha_u-1)c. Therefore

    A_u(B(u,v)) = B(u,v)+J in M/J.

By C, for every nonzero rank-one u, A_u restricts to the natural quotient inclusion on f(D). Take u,u' nonzero and distinct in the first coordinate; u+u' is also nonzero rank one. Since A_(u+u')=A_u+A_u', its restriction to f(D) is zero. But it is also the quotient inclusion. Therefore f(D) is contained in J, as claimed.

If K has no cyclic factor of order 2^(k-1), the quotient R is homocyclic of exponent 4 (all factors of order <=2^(k-2) disappear). Then M=2R=L', W fixes M, J=0, impossible. The same argument excludes any action fixing M. If the extension is split, the section of W consists of involutions, so q=0, also impossible. It suffices for this last argument that the restriction to W split. These conclusions do not assume centrality of K or complete reducibility.

## Remaining obligations

Exclude non-split extensions with mixed abelian 2-kernel having consecutive top cyclic orders 2^k and 2^(k-1), k>=2, and nonzero f(D) in [W,M] intersect 2R. In particular one must still use the stronger constraint that EVERY 2-element projecting to nontrivial h in H has order at most 2^k. The separate failure note and tensor-algebra model demonstrate why base rank-deficiency and the local kernel constraints alone do not suffice. Other characteristics, s>1, and nonabelian kernels remain outside the scope.

No final theorem or Lean declaration asserted. No changes to Target, Result, proof graph or STATUS. Verification: current runtime lacks lean/lake/elan/GAP; git ls-remote fails DNS. Python 3.13.5 exact local computation of the model succeeded. AGENTS.md requires running python3 scripts/verify.py before opening a PR, so none opened. Next: checkout this branch, run python3 Lucchini/Research/crown_square_model.py, lake exe cache get, and python3 scripts/verify.py. Obtain independent review (#5) of the square and commutator map argument. The verifier alone cannot check this prose proof.
