# Excluding order-64 2-kernels over the SL2(4) critical crown

Issue #3; continuation of crown-outer-action-multiplicity.md on this branch, local hypotheses (L1,L2) and its monolithic reduction. Paper proof, independent review and Lean verification outstanding. The specific Q is (F4^2)^2 semidirect SL2(4), with V=F4^2, H=SL2(4) isomorphic to A5, W=V^2, p=2. The kernel is assumed to have a normal 2-complement (including a 2-group kernel).

## Statement

Under (L1,L2) no such extension has |K|_2 <=64. Consequently an exponent-minimal group with this crown and 2-nilpotent kernel has |G|>=128*15360=1966080. This bound is conditional on the specified crown and kernel, not a bound for all counterexamples.

Use the monolithic quotient from the preceding note, writing G,K for the reduced group and its 2-group kernel. If the original |K|_2<=64, the reduced |K|<=64. We already know |K|>=64, d(K)>=4, exp(K)>=4, and that H embeds in GL(K/Phi(K)). Also W has nonzero image in Out(K). Any maximal-order 2-element x lies over (w,1) with w full rank over F4. Every lift of a rank-deficient w has order at most 2^(a-1), where 2^a is the 2-part of exp(G). In particular x^2 in K has order 2^(a-1)>=4. We only need to eliminate order 64.

Useful facts: [W,H]=W by faithfulness and irreducibility. GL_d(2) has order not divisible by 5 for d<=3. A faithful 4-dimensional F2 representation of A5 is irreducible (otherwise both proper subspace and quotient have trivial H-action and the image is a 2-group). In any representation of Q, the normal 2-subgroup W acts trivially on an irreducible Q-module by the fixed-space argument; in particular if H acts irreducibly on that representation space, W acts trivially. A nontrivial H-equivariant image of W=V^2 is a direct sum of copies of V. Its H-module kernel of multiplicity one consists of rank-deficient tuples, since Hom_H(V,V)=F4.

## 1. d(K)=4, |Phi(K)|=4

Put F=Phi(K), E=K/F. Both possible groups F of order 4 are abelian, and Aut(F) has order 2 or 6. Let A and B be the images in Aut(F) of K and G, respectively. A is a normal 2-subgroup of B, hence has order at most 2. The quotient B/A is an image of Q; H maps trivially to it by simplicity, and then W maps trivially because [W,H]=W. Hence B=A. The homomorphism K/F -> A is defined because F is abelian, and is equivariant for conjugation by lifts of H. Their action on A is trivial because |A|<=2. Irreducibility of the H-module E forces this homomorphism to be zero. Therefore F is central in G.

If F=C2^2, this contradicts monolithicity, since F has distinct central order-2 subgroups. If F=C4, K has class at most two, and its commutators have order dividing 2 (squares are central). Thus the square map E -> F/F^2 is an H-equivariant linear map, nonzero because F=K^2[K,K] and [K,K]<=F^2. This is impossible for irreducible E of dimension 4 and trivial target of dimension 1.

## 2. d(K)=5, |Phi(K)|=2, nonabelian K

Put M=Phi(K)=C2, necessarily central in G, E=K/M of dimension 5. Define the quadratic form q:E->M by squaring lifts. Its alternating polar form B is the commutator map. As K is nonabelian B is nonzero. Conjugation on E factors through Q and preserves q and B. H acts faithfully on E. If rank B=2, its radical has dimension 3 and quotient dimension 2. H acts trivially on both by the GL-order bound and simplicity, so acts through a 2-group on E, contradiction. Hence rank B=4 and radical R has dimension 1.

If q|R=0, the center Z(K) (inverse image of R) is elementary abelian of order 4. The G-action on Z(K) factors through Q because K centralizes Z(K). H acts trivially on Z(K) since |Aut(Z(K))|=6; then W acts trivially by [W,H]=W. This contradicts monolithicity as before.

If q|R is nonzero, the group of isometries of q embeds in Sp(E/R) of order |Sp_4(2)|=720. Indeed an isometry inducing identity modulo R fixes its unique nonzero element r and has form v->v+f(v)r, with f a linear functional; preservation of q and q(r)=1 force f=0. If W acted nontrivially on E, its image would be a nonzero sum of copies of V (order at least 16); H would act faithfully on it, and its image and the image of H would intersect trivially. The image of Q would contain a subgroup of order at least 16*60=960, impossible. Thus W acts trivially on E.

An automorphism of K acting trivially on E has form y->y c(yM) for a linear functional c:E->M, since it fixes M. There are at most 2^5 such automorphisms; the inner automorphisms form a subgroup of order |K/Z(K)|=16. Therefore the kernel of Out(K)->GL(E) has order at most 2. Since W acts trivially on E but has nonzero outer image of order at least 16, contradiction.

## 3. d(K)=5, abelian K: C4 x C2^4

This is a mixed abelian kernel, not covered by the earlier homocyclic obstruction (eaf12d8b). Write K additively, M=2K=C2, E=K/M, U=K[2]/M, T=E/U. Their dimensions are 5,4,1 respectively. Doubling delta:E->M has kernel U and is nonzero. The H-action on U is faithful: otherwise H acts trivially on U and T, hence through a 2-group on E, contradiction. Thus H acts irreducibly on U; W acts trivially on U and T.

The action of W on E now has form e->e+g_w(e+U), with g:W->Hom(T,U) an H-equivariant F2-linear map (the off-diagonal unipotent maps add under composition). If g is nonzero then it is onto, U is isomorphic to V, and ker(g) consists of rank-deficient tuples. But a maximal witness x over full-rank w centralizes x^2 of order 4; x^2 has nonzero image in T. Hence g_w=0, contradiction. Therefore g=0, i.e. W acts trivially on E.

Write alpha_w for conjugation on K induced by w. Since it acts trivially on E and fixes M, alpha_w-1 is given by a linear functional lambda_w:E->M. The map lambda:W->Hom(E,M) is H-equivariant and F2-linear: products of the differences vanish because they map into M and kill M. Its restriction map lambda_U:W->Hom(U,M) is nonzero; otherwise lambda factors through Hom(T,M), a trivial H-module, and is zero, contradicting nontrivial outer action on abelian K. By irreducibility of U, the nonzero map is onto, U* is isomorphic to V and U is isomorphic to V (V self-dual under the trace of its nondegenerate determinant pairing). Write S0=ker(lambda_U), a single copy of V in W.

Let P=pi^(-1)(W), a 2-group. Since W acts trivially on E, P/M is a class-at-most-two group with central elementary abelian kernel E and elementary abelian quotient W. The square map F:W->E obtained by squaring lifts modulo M is well-defined, since E is central of exponent 2. Its alternating polar form B:W x W->E is obtained by taking commutators modulo M, and both maps are H-equivariant. For every rank-deficient w, F(w) belongs to U, as all its lifts have order at most 4: exp(K)=4 and the maximal witness x with x^2 in K gives 2^a=8. Some full-rank w has delta(F(w)) nonzero.

### 3a. Natural-module alternating forms vanish

Every H-equivariant alternating F2-bilinear map beta:V x V->V is zero. Here is an elementary proof, avoiding any classification of modules. On the F4-line spanned by e=(1,0), the F2-basis e,omega e is changed by multiplication by omega via a GL_2(2) matrix of determinant 1. Alternation gives beta(omega e,omega^2 e)=beta(e,omega e). Equivariance for diag(omega,omega^(-1)) gives that this value is fixed by that matrix, which has no nonzero fixed vector on V. Hence the value is zero. SL2(4) is transitive on F4-lines (extend a nonzero vector to a determinant-1 basis), so beta vanishes on all dependent pairs. An alternating F2-bilinear map vanishing on dependent pairs factors through determinant: expanding beta(a+b,lambda(a+b))=0 shows beta(a,lambda b)=beta(lambda a,b), using characteristic 2 and symmetry of alternating forms. In a basis this gives beta(a,b)=L(det(a,b)) for an F2-linear map L:F4->V. Determinants are H-invariant, so its image is H-fixed, necessarily zero.

The accompanying exact check enumerates all 60 matrices of determinant 1 over F4 and solves the 1440 GF(2) linear equations on the 24 coefficients of an alternating bilinear map into V. Rank 24, nullity 0. Python 3.13.5, command python3 Lucchini/Research/asl2_alt_check.py. This checks the elementary lemma, not the group extension proof.

### 3b. The square map vanishes on every rank-one submodule

For any copy S of V in W, all its vectors are rank-deficient. Thus F(S) lies in U and B(S,S) lies in U, by polarization. Section 3a implies B(S,S)=0, so F|S is linear.

For u,v in S, choose lifts y,z in P. Since B(u,v)=0, c=[y,z] lies in central M of order 2. Then [y^2,z]=c^2=1. Equivalently lambda_v(F(u))=0 (the action difference on the square y^2 depends only on its image in E). If S differs from S0 then lambda_U restricted to S maps onto U*, hence F(u)=0 for every u in S.

To deal with S0, choose an H-module identification W=S0 direct sum S1, S1 another copy of V. Write vectors (a,b) with both coordinates in V. For any nonzero scalar z in F4 and a in V, the vector (a,za) belongs to a copy S distinct from S0, and (0,za) belongs to S1. Thus
    B((a,0),(0,za))=F(a,0)
for every z!=0, by polarization and the vanishing just proved. For z=1,omega,omega^2=1+omega, bilinearity implies F(a,0)=F(a,0)+F(a,0)=0. Consequently F vanishes on all rank-deficient vectors.

### 3c. Finish with the commutator identity

Define C(a,b)=B((a,0),(0,b)). Since F vanishes on the two coordinate submodules, F(a,b)=C(a,b). Since F(a,za)=0 for every z, the same determinant-factorization argument as in 3a (now using the cross bilinear map C: expanding C(a+b,a+b) gives symmetry, and expanding C(a+b,z(a+b)) gives balancing) shows C(a,b)=L(det(a,b)) for an F2-linear L:F4->E. Its image J is a nonzero subspace with delta|J nonzero, by the maximal witness. For every a!=0 the image C(a,V) is exactly J because det(a,V)=F4.

Take u=(a,0) with a!=0, and v=(0,b), lifts y,z. We have F(u)=0, hence y^2 in central M. The identity [y^2,z]=[y,z]^y [y,z] (using [y,z]=y^(-1)z^(-1)yz and k^y=y^(-1)ky) yields
    lambda_u(B(u,v))=delta(B(u,v)),
since c=[y,z] is in abelian K, its conjugate differs by lambda_u(c+M), and 2c=delta(c+M). (The inverse action equals the action here since u has order 2 in W.) Therefore lambda_(a,0)|J=delta|J for every nonzero a. Choose distinct nonzero a,a', so a+a'!=0. Linearity of lambda gives lambda_(a+a',0)|J=0, contradicting the same equality and delta|J!=0.

This eliminates the mixed abelian K at order 64.

## 4. Scope and handoff

For |K|=64, d(K)=6 would give elementary abelian K and is incompatible with exp(K)>=4; all remaining possibilities were d=4 or 5. Together with the preceding note the conditional bound follows. This is not a finite group-library search: the only computation is the independently reproduced 24-variable linear algebra check and earlier periodic arithmetic. No Lean declaration is claimed. Target, graph, Result and status remain untouched. Lean/Lake not installed and git DNS failed as recorded in the preceding note, so no verifier run or PR before the AGENTS.md requirement. First unresolved obligation for this concrete crown and 2-nilpotent kernel: classify or rule out p-critical monolithic extensions with |K|>=128, in particular higher-dimensional mixed abelian kernels and deeper nonabelian Frattini layers. Also other crown types and non-2-nilpotent kernels remain. Next: python3 Lucchini/Research/asl2_alt_check.py && python3 Lucchini/Research/crown_outer_action_check.py && lake exe cache get && python3 scripts/verify.py, then independent review and Lean formalization.
