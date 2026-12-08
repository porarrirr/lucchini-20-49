# Fixed-space polarization for central-derived class-two kernels

Refs #3, #1, #82, #83 (especially B); mathematical research, exploration, graph node target (off-route). The new delta is localizing the polarization to the H-fixed space of K/Z, without requiring H to act trivially on all of K/Z. Paper proof candidate, not Lean verified.

## 1. Statement

Let D be a finite field of characteristic two, H=SL2(D), W=(D^2)^2=M2(D) with left H action, Q=W semidirect H. Let pi:G->Q be onto with finite 2-group kernel K of class at most two, exp(K)|4, Z=Z(K), C=K' contained in Z(G). Suppose all lifts of rank-one translations and all lifts of all elements (w,h) with h a nonidentity involution of H have fourth power 1. (This is a subset of the selective forbidden-fiber hypothesis in #18/#20.) Suppose W acts trivially on Z/C, and C intersects 2Z trivially, where 2Z denotes the squares of elements of the abelian group Z. In particular the latter holds for elementary abelian Z.

Write V=K/Z and B:V x V->C for the alternating commutator pairing, in additive notation. Define R= {v in V^H : B(v,u)=0 for every u in V^H}.

**Claim:** for every translation w and every lift x, x^2 Z lies in R. More precisely the lift-independent square map is L(det(w)), for an F2-linear L:D->R. Thus:
- If R=0 and Z is elementary abelian, all translation lifts have fourth power 1, excluding selective order eight.
- R=0 holds in particular if V is semisimple as an F2[H]-module, without requiring trivial H-action.
- If R=0 and C intersects 2Z trivially, all translation fourth powers lie in 2Z. If independently the abelian-kernel exclusion for the given Q has been established (as proposed in #36/#43 and corroborating PRs for D=F4), every selective fourth-power witness must lie in C: otherwise G/C would be a selective extension with abelian kernel. Consequently this case is also excluded, conditionally on that exclusion.

The proof does not require W to centralize Z; its action may be a nonzero shear into C. The hypotheses concerning W on Z/C and the fixed-space radical are essential to the argument as written.

## 2. Square map and determinant (reproduce needed #82 facts)

Class-two collection and exp(K)|4 imply exp(C)|2 and all squares of K are central. Thus V is elementary abelian and B has zero radical by definition of Z. Since C is G-central, every conjugation preserves B.

For a lift y of a bad order-four element, alpha=conjugation by y, with A its action on V. Both y^4 and (ky)^4 are 1 for all k. Collect the word k alpha(k) alpha^2(k) alpha^3(k) for a product of two k's. The mixed central commutator correction is B(u,(3A+2A^2+A^3)v)=B(u,(A+A^3)v). It vanishes, so nondegeneracy gives A^2=1. Every rank-one translation is the square of an order-four element of Q: write w=u v^T, choose ell with kernel Du and ell(c)=1, then h=1+u ell is a nonidentity transvection and (c v^T,h)^2=(w,1). Since rank-one translations generate W, W acts trivially on V.

The preimage of W modulo Z is therefore a class-at-most-two group with central elementary abelian kernel V and elementary abelian quotient W. Its square map sigma(w)=x^2 Z is well defined, with bilinear polar. Rank-one w has sigma(w)=0 by choosing x=y^2 as above. Writing w=(u,v) in columns, the square map vanishes on either single-column subspace, so sigma(w)=P(u,v) for an F2-bilinear P. Rank-one vanishing implies P(u,lambda u)=0 for all lambda in D. Polarizing in u gives P(u,lambda v)=P(v,lambda u). First take lambda=1 (symmetry) and then use symmetry to get D-balance P(u,lambda v)=P(lambda u,v). In a D-basis e1,e2 we obtain sigma(w)=L(det(w)), L(d)=P(e1,d e2). Equivariance and determinant invariance show im L<=V^H.

## 3. Localize the central-shear polarization

Fix ANY k in K whose image v=kZ belongs to V^H. The preceding W-triviality on V means all q in Q fix v; this does NOT require that they fix every vector in V.

For w in W define L_w:U=Z/C -> C by L_w(z+C)=w(z)-z, well-defined since W fixes C and acts trivially on U. Each is a homomorphism, and w->L_w is additive and H-equivariant. For q in Q, choose a lift g and write gkg^-1=k delta_g with delta_g in Z. Put r_q=delta_g+C in U. Changing the lift only changes delta_g by C, hence r is well-defined. Composition gives r_(qs)=r_q+q r_s (the central factors commute). As W acts trivially on U, r|W is additive, and expansion of r_(hwh^-1) gives r_(hwh^-1)=h r_w. This remains valid when k itself is not H-fixed.

The map F(w,v')=L_w(r_v') (v' here ranges in W, not V) is F2-bilinear and H-invariant with values in the trivial elementary abelian module C. It is meaningful even if U has exponent four, since both maps factor through the relevant elementary images.

For a nonidentity transvection h, N=1+h, take q=(w,h), alpha=conjugation by a lift t, delta=delta_t. All such q are forbidden, so (kt)^4=t^4=1. As alpha(k)=k delta, with delta central in K, the four-factor norm equals, in Z,

    0 = 3 delta + 2 alpha(delta) + alpha^2(delta)
      = (alpha^2-1)delta + 2 alpha(delta).

Here q^2=(Nw,1), so the first term is in C and the second in 2Z. Their intersection is zero by hypothesis. Hence L_(Nw)(r_q)=0. Since r_q=r_w+r_h,

    F(Nw,w)+L_(Nw)(r_h)=0.

This is valid even if Nw=0. Polarize in w to eliminate the linear term, giving F(Nw,v')=F(Nv',w) for all w,v'.

Every H-invariant F2-bilinear scalar form on D^2 is Tr(c det(u,v')), c in D: the trace-determinant pairing is nondegenerate and invariant, and the commutant of the natural H-module consists exactly of scalar multiplications by D. For the latter, commuting with upper and lower transvections with parameter 1 forces an F2-linear endomorphism to have the form (u1,u2)->(f(u1),f(u2)); commuting with all parameters forces f(lambda a)=lambda f(a). Applying all scalar linear functionals on C, it follows that

    F((u1,u2),(v1,v2))=sum_(i,j) lambda_ij(det(ui,vj))

for additive maps lambda_ij:D->C. Choose w=(u,0), v'=(0,v). The transvection N is self-adjoint for determinant (h is an involutory isometry). The polarized equation implies lambda_12(det(Nu,v))=lambda_21(det(Nu,v)). This determinant ranges over D since N is nonzero. Therefore lambda_12=lambda_21. The diagonal determinants vanish, and cross terms cancel in characteristic two, so F(w,w)=0 for every w.

Now take x over a translation w and alpha=conjugation by x. We have alpha(k)=k delta with delta in Z. Since alpha(k^2)=k^2+2delta in additive notation on Z and W acts trivially on Z/C, 2delta lies in C intersect 2Z, so 2delta=0. Hence alpha^2(k)k^-1=2delta+L_w(r_w)=F(w,w)=0. But alpha^2 is conjugation by x^2. Thus B(sigma(w),kZ)=0. The choice of kZ in V^H was arbitrary, giving sigma(w) in R, as claimed.

## 4. Semisimple and conditional consequences

If V is semisimple over F2[H], it decomposes as V^H plus a direct sum of nontrivial simple modules. For each fixed v, B(v,-) is an H-homomorphism to the trivial module C, so vanishes on all these nontrivial summands. If v also pairs to zero with V^H, it pairs to zero with V, hence v=0. This proves R=0 in the stated case. More generally it is enough that the fixed-space restriction of B has zero radical, without semisimplicity.

When R=0, x^2 in Z and x^4 in 2Z. If Z is elementary abelian this is already a contradiction to a selective witness. For general Z under C intersect 2Z=0, if the independent abelian-kernel exclusion for Q holds, x^4 must lie in C, giving the contradiction. This use of abelian elimination is conditional; no global proof of it is asserted here.

Without semisimplicity, R need not vanish. For example let H=SL2(4) and M=F2[H] its regular permutation module, V=M plus its dual, B the alternating evaluation pairing B((a,f),(b,g))=f(b)+g(a). B is nondegenerate and H-invariant. The two fixed lines are generated by the constant sums of the two permutation bases, and their pairing is |H| mod 2=0. Thus R=V^H has dimension 2. This refutes a purely module-theoretic shortcut claiming nondegeneracy always passes to fixed points. It is NOT a selective extension or a counterexample to 20.49.

## 5. Verification and first unresolved goal

Exact Python 3.13.5 regression in Lucchini/Research/fixed_space_polarization_check.py: construct the entire invariant scalar-form parameter space, impose all polarized rows on basis pairs for every transvection in SL2(D), and independently check the diagonal constraints. GF(2), GF(4), GF(8), GF(16): respectively 48, 960, 9072, 65280 rows, ranks 1,2,3,4, survivor dimensions 3,6,9,12. The 120-dimensional regular-plus-dual control has fixed radical dimension two. Runtime 1.66 s, peak 98068 KiB on local run. No GAP group-library or crown extension enumeration; these are auxiliary linear algebra checks, not a verification of the group-theoretic proof.

Lean/Lake/Elan/GAP not installed; git ls-remote failed DNS. Repository cache, tests and verifier **not run**. No formal declarations, graph changes, active route, Target, Result or verification changes. Independent review #5 required.

First unresolved mathematical goal: eliminate the possibility that the determinant square image lies in the nonzero radical of V^H, or deal with W nontrivial on Z/C (and, for exponent-four centers, C intersect 2Z nontrivial). The mixed norm identities may provide additional restrictions on the nonsemisimple H-fixed submodule. The actual global class-two test in #74 and arbitrary kernels remain open.

Next commands:
    python3 Lucchini/Research/fixed_space_polarization_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: the cocycle identity for r_q attached to an H-fixed coset kZ and the transvection polarization, with the scalar commutant lemma as a separate obligation. No issue closed and no complete proof/refutation claimed.
