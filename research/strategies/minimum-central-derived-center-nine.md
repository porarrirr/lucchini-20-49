# Exclusion of the rank-nine center minimum profile

Refs #1, #3, #90, #104, #82; graph node target, exploration. Mathematical research, paper proof candidate, not Lean-verified. This addresses the remaining minimum profile (log2 |Z(K)|, dim K/Z(K))=(9,2), not arbitrary larger kernels.

## 1. Setup and exact claim

Let D=F4, H=SL2(D), T=D^2 regarded as an F2H-module, W=T+T=M2(D), and Q=W semidirect H acting on the left. Let pi:G→Q be a finite extension with 2-group kernel K of class two and exponent dividing four. A GOOD 2-element of Q is a rank-two translation, and every other 2-element is BAD. Assume that all BAD lifts have fourth power one and some GOOD lift has order eight.

In the nonabelian minimum quotient from #90, C=K' is central of order two, A=Z(K), V=K/A is elementary abelian with nondegenerate alternating commutator pairing b:V×V→C, and every nonzero Q-invariant subgroup of A contains C. We prove impossibility if dim V=2 and A has exactly the H-composition factors C and two nontrivial factors of dimension four. In particular this excludes the residual (9,2) profile of #90. We use the abelian exclusion and the minimum-order bounds of #90/#104 only for the final numerical corollary.

In this profile A is elementary abelian: otherwise 2A is nonzero, hence contains C; doubling identifies A/A[2] with 2A, producing a trivial composition factor both in A/A[2] and A[2], impossible. H acts trivially on V since H is simple of order 60 and GL2(2) has order 6.

For clarity, W also acts trivially on V. For any lift t of a BAD order-four element q, put alpha=conj(t). The ordered norm k alpha(k) alpha²(k) alpha³(k) is one for every k in K. Polarizing in k and l, the mixed correction in C is the sum of b(alpha^i l,alpha^j k) over i<j. Since C is fixed, this equals b(l,(alpha+alpha³)k) (three terms of difference 1, two of difference 2, one of difference 3). Nondegeneracy gives alpha²=1 on V. Every rank-one translation w is q² for such a q: write w=a b^T, choose an involutory transvection h with im(1+h)=Da, and choose y with (1+h)y=w. Then q=(y,h) has square w. Rank-one translations span W, proving the assertion. This also gives an involutory lift of each nonzero rank-one translation, namely t².

Thus all Q acts trivially on V. For a fixed k in K and g in G define z_g in A by gkg^-1=k z_g. Use additive notation in A. Then z_gg'=z_g+pi(g)z_g'. Changing g by a kernel element changes z_g by an element of C, so z modulo C is a Q-cocycle. Write D_w=w-1 on A. For g over w in W, g² belongs to K and
    b(g² A,kA)=D_w z_g.                                      (1)
The square coset s(w)=g² A is independent of the lift: (lg)² A=g² A because V has exponent two and g acts trivially on V. Hence s(w)=0 on rank-one w and zero. An order-eight witness x must have s(pi(x)) nonzero, since A is elementary. In particular some fixed k has D_w z_x nonzero by nondegeneracy.

If h is a nonidentity involution of H and q=(w,h), q is always BAD (order two or four). For any lift t of q, (kt)^4=t^4=1. Collecting the central discrepancies in the ordered norm yields 3z_t+2q z_t+q² z_t=0. Since A is elementary and q²=(1+h)w this becomes
    D_((1+h)w) z_t=0.                                       (2)

Put U=A^W. This is Q-invariant and contains C. Its dimension is 1, 5 or 9 by the composition factor count. If U=A, (1) gives s=0, impossible. We treat the other two cases.

## 2. U has dimension five: a cocycle and simple-head comparison

Here S=A/U is a nontrivial simple four-dimensional H-module and W acts trivially on S. (In fact W acts trivially on every simple Q-module in characteristic two, by the nonzero W-fixed-space argument and normality.) Thus each D_w maps A into U, kills U, and gives a linear map S→U, denoted L_w. Also L_(w+u)=L_w+L_u because D_w D_u=0.

For the fixed k of (1), let d_q=z_g+U for any lift g of q. This is a cocycle into S. On W it is additive and H-equivariant: the cocycle formula for hwh^-1, using trivial W-action on S, cancels the terms from h and h^-1. If d|W=0, (1) gives zero for every translation, contrary to our choice of k. Otherwise d:W→S is onto and has kernel W0 a simple natural summand, with a complementary simple summand W1. For q=(w,h) equation (2) reads
    L_((1+h)w)(d_w+d_h)=0.
Replace w by w+u for u in W0. Since d_u=0 and L is additive, subtraction gives
    L_((1+h)u)(d_w+d_h)=0
for every w. As d_w runs over S, this gives L_((1+h)u)=0. The images of 1+h for all nonidentity involutions span W0, by the transvection description on the natural module. Therefore W0 acts trivially on A.

For each w write w=u+v with u in W0, v in W1. Then L_w=L_v and d_w=d_v. As every element of W1 is rank at most one, (1) gives L_w d_w=L_v d_v=0. This contradicts the choice of k. No assumption of split G or semisimple A is used. This argument in fact works whenever A is elementary, Q acts trivially on V, and A/A^W is simple.

## 3. U=C: fixed layers and an alternating-form obstruction

Define A2={a in A : D_w a belongs to C for every w}. Then A2/C=(A/C)^W is nonzero, and the map a+C ↦ (w ↦ D_w a) embeds A2/C as an H-submodule of Hom_F2(W,C). The natural module T is simple (H is transitive on nonzero vectors) and self-dual by the trace determinant pairing. W=T+T is semisimple, so A2/C has dimension four or eight.

If A2=A, the following polarization (also #90) suffices. For fixed k define lambda(w,a+C)=D_w a in C, a bilinear H-invariant pairing. Let d_w=z_g+C be the restriction of the cocycle to W; it is additive and H-equivariant as W acts trivially on A/C. Put F(w,u)=lambda(w,d_u). By (2), F((1+h)w,w)=lambda((1+h)w,d_h). Polarizing in w gives F((1+h)w,u)+F((1+h)u,w)=0. H-invariance and h²=1 imply the second term is F(u,(1+h)w). The images of 1+h span W, so F is symmetric. Its diagonal is additive and vanishes on rank-one translations by (1); hence it vanishes everywhere, contradiction.

Suppose instead dim A2=5. Set S=A/A2, a simple four-dimensional H-module with W acting trivially. Let W0 be the annihilator in W of A2/C under the pairing just defined. This is a simple summand of dimension four; W0 acts trivially on A2. Put T0=W/W0, isomorphic to T. Since D_w A⊆A2, commuting D_u and D_w for u in W0 gives D_w D_u A=0, hence D_u A⊆U=C. The map u↦(a+A2 ↦ D_u a) is additive and H-equivariant from W0 to S*. We show it vanishes.

For a in A, define the form on T0
    B_a(w+W0,v+W0)=D_w D_v a in C.
This factors through T0 in both variables: D_w D_v a is zero if v is in W0 (D_v a in C), and the operators commute. It is bilinear since the third iterated D on A vanishes (D_W A⊆A2, D_W A2⊆C, D_W C=0), symmetric by commutation, alternating by D_w²=0. It depends only on a+A2, and defines an H-linear injection S→Alt(T0,C). Indeed if B_a is zero then D_v a is W-fixed for all v, so D_v a∈C for all v and a∈A2.

We claim Hom_H(T,Alt(T,C))=0. Here Alt denotes the F2-space of alternating bilinear forms. Extend scalars to F4. The natural restriction-of-scalars module splits as the two two-dimensional natural and Frobenius-twisted modules X and X^(2); this is the standard splitting F4⊗_F2 F4 ≅ F4×F4 given by the two field embeddings. Both modules are self-dual via determinant. Thus the alternating-form space after extension is the direct sum of the trivial exterior-square lines of X and X^(2) and X⊗X^(2). Take the upper-unipotent subgroup P={[[1,t],[0,1]]:t∈F4}. In the tensor product, write basis e⊗e', e⊗f', f⊗e', f⊗f', with f↦f+t e and f'↦f'+t²e'. A P-fixed vector must have f⊗f' coefficient zero, and its middle coefficients satisfy b t²+c t=0 for every t. Taking t=1 and a primitive t gives b=c=0. Hence the fixed tensor line is e⊗e'. The diagonal torus diag(a,a^-1) acts on this line by a³=1; it also fixes the two exterior-square lines. It therefore acts trivially on the entire P-fixed part of Alt (over F4, and hence over F2). On T^P, which is the natural line over F4, a primitive a acts without fixed nonzero vectors. Any H-linear map must vanish on T^P since a-1 is invertible there; transitivity of H on the nonzero natural vectors forces it to vanish everywhere. This proves the claim without classifying the simple F2H-modules.

If the map W0→S* above were nonzero, simplicity would give S*≅W0≅T and thus S≅T. The injection into Alt just constructed would contradict the claim. Hence W0 acts trivially on A.

Finally, for u in W0 choose a lift r. For each k as above compare equation (2) for lifts t over (w,h) and rt over (u+w,h). Their actions on A coincide since r fixes A; their deviations satisfy z_rt=z_r+z_t. Also their squares act identically on A, because (1+h)u∈W0. Subtraction gives D_((1+h)w)z_r=0 for all w,h, hence z_r∈A^W=C. As r fixes A, the deviation k↦z_r(k) is a homomorphism K→C killing A. Nondegeneracy of b realizes every such linear form by conjugation by a kernel element. Adjusting r by a kernel element therefore makes r centralize K. For any w=u+v in W0+W1, choose such an adjusted lift r of u and an involutory lift t of v (or t=1 if v=0). The conjugation by rt on K equals that by t and its square is identity. Thus (rt)² lies in K and centralizes K, so lies in A and (rt)^4=1. By lift-independence of s, every lift over w has square in A and fourth power one. Contradiction.

This exhausts the three possible dimensions of U, proving the stated exclusion.

## 4. Conditional numerical consequence and remaining obstacles

Using #90's least-order reduction, a nonabelian minimum at |K|=2^11 must have profile (9,2) or (5,6); #104 eliminates the second and the argument above the first. Conditional on the independently reported fixed-Q abelian exclusion (#79/#84/#107) and the validity of #90/#104, the lower bound for class-two exponent-dividing-four kernels with K' central in G improves from |K|≥2^11 to |K|≥2^12. Since |Q|=15360, the corresponding group-order bound is 62,914,560. This is not a bound for all counterexamples to 20.49.

First unresolved mathematical goal: handle |K|=2^12 and larger, including extra trivial center composition factors or additional nontrivial ones, and the noncentral-derived branch. In the present argument the two new leverage points are the simple quotient A/A^W and the injection of the upper fixed-layer quotient into alternating forms. For higher dimensions the simple quotient argument need not force the annihilator of d to kill A, and the alternating-form injection need not contradict the available composition factors. Do not extrapolate without proof.

## 5. Evidence and handoff

Companion exact Python 3.13.5 computation in Lucchini/Research/center_nine_check.py enumerates all 64 alternating forms on the four-dimensional F2 natural module. Exactly eight are fixed by the upper-unipotent subgroup; all eight are fixed by the torus. The natural P-fixed space has four vectors and no torus-fixed nonzero vector. It also checks the comparison tensors from all 15 involutions: 3840 rows, rank 16 of 16. PASS. Blob SHA of the executed script and branch readback both 0fed676675cf65a7465562329f67cf78415b18b8. This is a small linear algebra control, not a GAP group search, enumeration of extensions, or Lean proof.

Lean/Lake/Elan/GAP unavailable locally; git ls-remote failed with "Could not resolve host: github.com". Repository cache, tests and verify.py not run. First formal goals: the alternating-form injection and the P-fixed torus lemma, followed by the simple quotient comparison in Section 2. Independent review #5 required.

Next commands on configured checkout:
    python3 Lucchini/Research/center_nine_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No graph, Target, Result, active_route or verification changes. No final proof or refutation; do not close #1/#3 or merge before required checks.
