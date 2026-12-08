# Augmentation-ideal bound for the top abelian kernel of a crown extension

Refs #3 and #1 (graph node `target`); mathematical research, exploration. Paper proof candidate, not Lean-verified. Builds on the [crown witness localization](https://github.com/porarrirr/lucchini-20-49/blob/2863e27be33b91227049643447468d09e65976fe/research/strategies/abelian-crown-exponent-deficit.md), [nilpotent word-deletion lemma](https://github.com/porarrirr/lucchini-20-49/blob/e911cbcb3f4c7919ea1a33dea69bf9ff0ff29779/research/strategies/sylow-power-obstruction.md), and the [abelian 2-kernel analysis](https://github.com/porarrirr/lucchini-20-49/blob/ada8dd529333ce357c7eb8d8a2ca15f5d90e6ad7/research/strategies/abelian-2-kernel-top-square.md). Literature: Detomi–Lucchini–Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, https://arxiv.org/abs/1410.7569. The new scope is arbitrary characteristic, saturated crowns (and more generally a maximal p-witness over the base), including nonabelian kernels when the witness survives in their top abelian quotient.

## Statements

Let G be finite exponent-minimal (no proper subgroup has equal exponent), pi:G -> Q=W semidirect H a surjection, W=V^t for a faithful irreducible elementary abelian p-module V, D=End_H(V), t>=2. Write K=ker(pi), a=v_p(exp G), k=a-1. Assume there exists an element x of order p^a with pi(x) in W. Necessarily pi(x) is nonzero, k>=1, and x^p has order p^k. The assumption holds for a saturated crown t=dim_D V, in particular for the critical crowns with dim_D H^1(H,V)=1 considered in the cited notes.

Let A be the p-primary component of K/[K,K], let A[p^(k-1)] be the subgroup killed by p^(k-1), and put M=A/A[p^(k-1)]. Let N be the kernel of the canonical surjection K -> M. Suppose x^p has nonzero image in M. This assumption is automatic if K is abelian.

Then:
1. **t<=p.** More precisely let I be the augmentation ideal of F_p[W] acting on M via conjugation. For every proper coordinate subset J, I(W_J)^(p-1) M=0. Globally, I^d M=0 for d>t(p-2)/(t-1). The p-group P=pi^(-1)(W)/N has class at most floor(t(p-2)/(t-1))+2, at least max(p,t), and exponent p^2.
2. If t=p, P has class exactly p, I^(p-1)M=0, and there is a nonzero H-equivariant F_p-linear map f: exterior_D^p V -> I^(p-2)M such that for every lift y in P of w=(v_1,...,v_p), y^p=f(v_1 wedge ... wedge v_p). Here the target is an F_p-space, not assumed to be a D-module. W acts trivially on the image. In particular if t=p=dim_D V and H is perfect, the image is a nonzero H-fixed subspace of I^(p-2)M.
3. For arbitrary K and t>p, every maximal p-witness over W has its pth power in N. Thus an abelian kernel is impossible, and passing to the top of the abelianization cannot preserve a maximal p-witness. This is an obstruction, not a claim that the general kernel is abelian.

## 1. Localization and reduction to an elementary abelian kernel

Every proper subgroup of Q containing H contains a conjugate of each q-element of Q for q!=p: coprime averaging conjugates each q-element into H. Its preimage in G therefore attains every q-part of exp G except possibly p; exponent-minimality forces its p-part to be at most p^k. In particular this holds for H, so the p-part of exp K is at most p^k.

For a rank-deficient tuple w in W (D-linear dependence among its coordinates), choose a nonzero D-linear coordinate combination ell:W -> V with ell(w)=0. Its kernel is H-invariant and proper. All p-elements above w lie in pi^(-1)(ker(ell) semidirect H), so have order dividing p^k. This includes the case w=0 and implies pi(x)!=0.

For saturation t=dim_D V, every maximal p-witness lies over W. Indeed if pi(x)=(w,h) and h!=1, faithfulness gives dim_D V/(h-1)V<t. A nonzero coordinate combination ell takes w to (h-1)z for some z. In V semidirect H the pair (ell(w),h) lies in a conjugate of H. The preimage of this conjugate under (ell,id_H)pi is proper, contains x, and attains all other prime-powers (the same coprime averaging argument). Contradiction.

The quotient M is elementary abelian since exp A divides p^k, and N is characteristic in K and normal in G. Let P be the preimage of W in G/N; it is a p-group with elementary abelian kernel M and quotient W. Every element y of P over a deficient w has a p-element lift in G: take a suitable power of any lift, divisible by its prime-to-p order part and congruent to 1 modulo the order of its image. The p-element lift has order at most p^k, so its pth power lies in K and is killed by p^(k-1); hence y^p=1 in P. Also P has exponent at most p^2 because kernel and quotient are elementary abelian, and x has image of order p^2 in P by the survival assumption. The conjugation action on M factors through W, since M is abelian.

## 2. Augmentation ideal and norm polarization

For any deficient w, all lifts y and b y (b in M) have pth power 1. The standard power formula with an abelian normal subgroup gives
    0 = (1+alpha_w+...+alpha_w^(p-1)) b = (alpha_w-1)^(p-1) b
in additive notation for M, where alpha_w is conjugation by y.

Lemma: if U is elementary abelian and an F_p[U]-module M satisfies (u-1)^(p-1)M=0 for every u in U, then I(U)^(p-1)M=0.
Proof: in R=F_p[U] let I_U be the augmentation ideal and L the ideal generated by (u-1)^(p-1). Mod I_U^2, (uv-1)=(u-1)+(v-1). For n=p-1, polarization of the nth power in the commutative associated graded algebra shows that the product of n degree-one generators is a linear combination of pure nth powers of sums: explicitly
    n! X_1 ... X_n = sum_{S subset {1,...,n}} (-1)^(n-|S|) (sum_{i in S} X_i)^n.
Here n! is invertible in F_p and each sum is the degree-one part of (product_{i in S} u_i)-1. Thus I_U^n is contained in L+I_U^(n+1). In R/L, the image of I_U has equal nth and (n+1)st powers, hence nth power zero by nilpotence. Nilpotence follows by choosing a finite F_p-basis u_i of U: R is the truncated polynomial algebra F_p[X_i]/(X_i^p), X_i=u_i-1. This proves I_U^n subset L; L annihilates M.

For any proper subset J of coordinates, every element of W_J is deficient, so I(W_J)^(p-1) M=0. Choose F_p-bases of each coordinate. The ideal I^d is generated by products of d generators u-1 from these bases. If such a product has d_i factors from coordinate i, it annihilates M whenever d-d_i>=p-1, by commutativity and the preceding result applied to the complement of i. Thus a product can act nontrivially only if (t-1)d=sum_i(d-d_i)<=t(p-2). This proves the global bound.

## 3. Nilpotency class and full-support power words

Since P/M is abelian, gamma_2(P) is contained in M and gamma_j(P) is contained in I^(j-2)M for j>=2. Therefore class(P)<=floor(t(p-2)/(t-1))+2. P has exponent p^2 and is generated by its coordinate preimages of exponent p; it cannot be regular. The standard theorem that finite p-groups of class <p are regular (and that elements of order dividing p form a subgroup in a regular group) gives class(P)>=p.

Also class(P)>=t. Here is the independent word argument, including the boundary. Write any lift of w as a product y_1...y_t with y_i over coordinate i, absorbing a residual kernel element into y_1. The word (Y_1...Y_t)^p evaluates to 1 whenever at least one input is deleted, by the deficient-lift property. In the free nilpotent group F of class c=class(P) on t generators let e_i delete generator i. The e_i commute. Starting with the word w_0, replace successively w by w e_i(w)^(-1) for i=1,...,t. The final word b belongs to every ker e_i and has the same evaluation on the chosen tuple as w_0, since each deleted word evaluates to 1. For j<t the product of the additive operators (1-e_i) on gamma_j(F)/gamma_(j+1)(F) is zero: the quotient is generated by weight-j simple commutators, each omitting some input. If b lies in gamma_j, its image is fixed by that product, hence zero. Induction puts b in gamma_t(F). For c<t, b=1, contrary to existence of a lift of order p^2. Combining bounds:
    t <= floor(t(p-2)/(t-1))+2
implies (t-2)(t-1)<=t(p-2), or t^2-(p+1)t+2<=0. For integer t>=p+1 the left side is at least 2, impossible. Thus t<=p.

For t=p the global ideal bound gives I^(p-1)M=0, and the class bounds force class(P)=p. In the free class-p group, b lies in gamma_p(F), central. Applying the product of (1-e_i) to b on this abelian group expresses it as a product of weight-p simple commutators containing each of the p inputs once. Every such commutator in P is multilinear on P/gamma_2(P) (standard lower-central-series commutator calculus). Its evaluation is unchanged when one input is altered by an element of M: the additional commutator with an M-entry vanishes; if the M-entry occurs in one of the first two slots of a left-normed commutator, its value lies in I^(p-1)M=0, and if it occurs later, the preceding commutator is already in M and [M,M]=1. This applies to p=2 as well.

Consequently the power map of a lift is independent of the chosen lift, is separately F_p-linear in each of the p coordinates, and takes values in gamma_p(P) subset I^(p-2)M. Denote the map by beta. It vanishes on all D-linearly dependent tuples. Fix all but two arguments: beta(...,v,...,cv,...)=0 for every c in D. Polarizing first with c=1 gives antisymmetry under exchanging the two arguments, and polarizing for arbitrary c gives D-balancing (moving a scalar between slots). Thus beta factors through the D-exterior power of V, viewed as an F_p-vector space. This yields f as stated. Conjugation by lifts of H gives H-equivariance, and f is nonzero by the maximal witness. I^(p-1)M=0 implies W fixes the target. For dim_D V=p, H acts on the exterior power through det_D; perfect H has trivial determinant character.

## 4. Boundary is not excluded by rank-deficient power constraints alone

A local metabelian example at p=t=3 verifies that the boundary cannot be dismissed merely because all deficient lifts have order p. Let V=F_3^3, W=V^3. On the vector space J=W direct sum (W tensor W) direct sum F_3 z, define multiplication by:
- degree-one times degree-one: the tensor product;
- degree-one times degree-two and degree-two times degree-one: the trilinear functional lambda(u tensor v tensor w)=det(u_1,v_2,w_3) times z;
- all products of total degree >=4: zero.

Associativity follows on homogeneous triples: only three degree-one inputs can yield a nonzero triple product, and both bracketings equal lambda times z. The algebra is nilpotent, J^4=0; J^2 is square-zero. Thus P=1+J is a finite 3-group, M=1+J^2 is elementary abelian, P/M=W. For any lift 1+j of w, in characteristic 3,
    (1+j)^3=1+j^3=1+det(w_1,w_2,w_3) z.
In particular all deficient lifts have order dividing 3, but full-rank lifts have order 9. The group is metabelian since P/M and M are abelian, and class exactly 3 by the argument above. The natural SL_3(3)-action on V extends to the algebra by the tensor action in degree two and trivial action on z. This is only a local example; it does NOT assert that the semidirect product is exponent-minimal, that its quotient is generator-critical, or that s=1. It cannot refute the conjecture. The test module below checks all 3^9 base vectors, not all elements of the enormous group; the displayed algebra identity establishes the uniform lift property without enumerating the kernel.

## Remaining obligation and verification

For arbitrary abelian kernels and saturated crowns, multiplicity t>p is now excluded, and t=p requires a nonzero determinant-type power witness. The local example shows that at odd p the rank-deficient constraints alone can admit a boundary witness. One must impose the restrictions on lifts with nontrivial H-component, or exploit the cohomology of H and its action on the radical layers. The main conjecture also still requires nonsaturated crowns and arbitrary kernels where the witness dies in the top abelian quotient.

No graph node, selected route, Target, Result, or verification files modified. Mathematical note is independently reviewable; verification status: not run. Runtime has no Lean/Lake/Elan/GAP and git ls-remote fails DNS. Python 3.13.5 ran the determinant test (19683 vectors, 11232 nonzero cubes). No GAP or Lean check claimed. Per current AGENTS.md open a draft PR; next command in a configured checkout: python3 Lucchini/Research/crown_augmentation_boundary.py && lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. First unresolved goal: rule out the determinant witness at t=p using restrictions on nontrivial H-component lifts, or construct an exponent-minimal extension; obtain independent review (#5).
