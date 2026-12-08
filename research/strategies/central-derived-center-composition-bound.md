# Center composition-factor obstruction for central-derived class-two kernels

Refs #3, #1, #18, #36, #75, #80, #81, #82. Mathematical research, graph node target (exploration). Paper proof candidate; no selected-route or graph change. Unlike the earlier center 2-rank bound, this uses the composition factors of the entire abelian center (including order-four elements), and gives a bound on the total kernel order.

## Statement and scope

Let D=F4, H=SL2(D), W=M2(D) additively, Q=W⋊H with H acting on the left. Call a 2-element of Q GOOD if it is a translation of rank two, and BAD otherwise. Suppose pi:G→Q has a finite 2-group kernel K of class at most two and exponent dividing four, with [K,K] central in G. Assume all BAD lifts have fourth power one, and some GOOD lift x has order eight.

Pass to a quotient of least order among quotients over Q retaining x's order eight. If its kernel is abelian this falls in the independently reported abelian exclusion (#36 and related PRs). Otherwise, in this minimal quotient, put C=[K,K], A=Z(K), V=K/A. Then:

* C has order two; V is elementary abelian and admits a nondegenerate alternating pairing into C.
* A has at least one nontrivial H-composition factor (composition factors of the finite abelian 2-group regarded as an H-module, not just those of its involution subgroup).
* If H acts trivially on V, or if V^H=0, A must have at least two nontrivial H-composition factors.
* Consequently |K|≥2^11. If V^H=0, then |K|≥2^13.

The first lower bound is 2048 (|G|≥31,457,280), and the second is 8192 (|G|≥125,829,120). No abelian-kernel computation is needed for these statements in the nonabelian minimal quotient. Conditional on the existing abelian exclusion, the first bound applies to every selective extension in the stated central-derived class-two exponent-four subclass. Neither bound covers arbitrary class-two kernels or proves 20.49.

## 1. Minimality and basic crown facts

In the chosen quotient every nontrivial G-normal subgroup of K contains x^4, since otherwise quotienting by it retains the witness and all forbidden power bounds, class and exponent bounds, and centrality of the derived subgroup. If K is nonabelian, any order-two subgroup of the central nontrivial [K,K] is G-normal. Thus all such subgroups equal <x^4>. A class-two group of exponent dividing four has commutator exponent dividing two by (uv)^4=u^4 v^4 [v,u]^6 and [u^4,v]=[u,v]^4; hence C=[K,K]=<x^4> has order two. Every square of K lies in A. The commutator pairing b:V×V→C is alternating bilinear with zero radical. Thus dim_F2 V is positive and even.

Write W=T⊕T with T=D². T is a simple F2H-module since H acts transitively on its nonzero vectors. Its endomorphism ring is D: an F2-linear endomorphism commuting with upper and lower unipotents preserves the two coordinate lines, and the relation f(tb)=t g(b) from commuting with upper unipotents forces both coordinate functions to be multiplication by the same scalar. In particular every simple H-submodule of W consists of rank-at-most-one matrices (the coordinate projections express it as a scalar graph or a coordinate copy), and any such submodule has an H-stable complementary simple summand. Every vector of T is fixed by a nonidentity involution of H (a transvection with the vector on its fixed line). Also [W,H]=W and H=A5 is perfect; every nontrivial simple F2H-module has dimension at least four, since GL_r(2) for r≤3 has order prime to five and H is simple. The natural T has dimension four and is self-dual, via the trace of the determinant pairing.

The Q-action on A is well-defined; so is the action on V. The following basic consequences of the mixed identity are included for completeness.

For t above an order-four element q, all (kt)^4=t^4=1. The ordered norm N(k)=k alpha(k) alpha²(k) alpha³(k), alpha=conjugation by t, is identically one. Collecting N(kl) relative to N(k)N(l) gives the central mixed correction product over i<j of [alpha^i(l),alpha^j(k)]. Since C is central in G of exponent two, this reduces to b(v,(alpha+alpha³)u)=0 on V, and zero radical forces alpha²=1 on V. Every nonzero rank-one w is the square of an order-four q: take a nonidentity transvection h with image(1+h)=im(w), and choose u with (1+h)u=w. Then (u,h)^2=(w,1). Hence W acts trivially on V, and every rank-one translation admits an involutory lift.

For g above W write alpha_g(k)=k z_g(k) with z_g(k)∈A. Then (kg)^4=(k alpha_g(k)g²)^2=z_g(k)^2 g^4, since k²,z_g(k) are central in K. The BAD rank-one fibers force z_g(k)^2=1 for every k for rank-one g. The property extends under products using z_(g h)(k)=z_g(k) alpha_g(z_h(k)), and holds for kernel elements since C has exponent two. Since rank-one translations generate W, it holds for all g above W. Thus fourth powers of all translation lifts are independent of the lift, even if A has exponent four.

Let N=pi^-1(W). In N/A the kernel V is central elementary abelian, and the quotient W is elementary abelian. The square of a lift, modulo A, is therefore a well-defined quadratic map s:W→V. It vanishes on rank-one matrices by the involutory lift observation. Writing matrices by columns a,b, the vanishing on the axes means s(a,b)=B(a,b) for an F2-bilinear map B. The identities B(a,ca)=0 for c∈D polarize to B(a,cb)=B(b,ca). Taking c=1 gives symmetry and hence B(a,cb)=B(ca,b). Expanding in the two coordinate basis vectors yields s(w)=L(det w) with L:D→V F2-linear. Equivariance and determinant invariance give im L⊆V^H. In particular V^H=0 implies all squares over W lie in A.

If W centralizes A, then each g above W fixes both V and A. The map z_g:K→A is a homomorphism factoring through V, so its values have order dividing two, and alpha_g²=1. Thus g²∈A, and A≤Z(N); all squares of N are central and N is class at most two with commutator exponent at most two. The fourth-power map on N is a homomorphism, kills K and all rank-one lifts, and hence kills N. This contradicts x's order eight. Therefore W acts nontrivially on A.

## 2. Center module lemma (main new structural delta)

Let A be any finite abelian 2-group with Q-action such that every nonzero Q-invariant subgroup contains a fixed subgroup C of order two. Assume W acts nontrivially. If A has at most one nontrivial H-composition factor, then A^W is cyclic and W has a nonzero H-submodule acting trivially on A. This lemma does not require exponent four.

Use additive notation and delta_w=w-1. Write U=A^W. A finite abelian 2-group with only trivial H-composition factors has trivial H-action: the subgroup of automorphisms acting trivially on a composition series of order-two factors is a 2-group (induction on the length, since the kernel at each step embeds in Hom(A/A1,A1) with |A1|=2). Perfect H has no nontrivial image in a finite 2-group. If H acts trivially on any Q-module then so does W, since [W,H]=W.

Suppose U contains a nontrivial H-composition factor. Then A/U has only trivial H-factors and is Q-trivial, so delta_w maps A into U, kills U, and takes values in U[2] because w²=1. For each a∈A the map w↦delta_w(a) into U[2] is additive and H-equivariant (H fixes a modulo U, and W fixes U). Since W is a sum of two nontrivial simple H-modules, any nonzero image contains a nontrivial simple H-submodule of U[2]. This is Q-invariant (W fixes U) and cannot contain the trivial C, contradiction. Thus W would act trivially, against hypothesis. Consequently U has only trivial H-factors, hence is Q-trivial. Its subgroup of elements of order dividing two is exactly C by minimality, so U is cyclic.

Define A2={a∈A : delta_w(a)∈U for every w∈W}. This is Q-invariant and A2/U=(A/U)^W is nonzero since A/U is a nonzero finite abelian 2-group acted on by a 2-group (orbit counting). The map

    A2/U → Hom_F2(W,C),   a+U ↦ (w ↦ delta_w(a))

is well-defined, injective and H-equivariant: W fixes U and delta_w(a) has order dividing two, by w²=1. Thus A2/U is elementary abelian and semisimple isotypic of type T*. Since at most one nontrivial H-factor is available, its dimension is exactly four. Its annihilator W0 in W has dimension four, is H-invariant, and fixes A2 pointwise. The remaining A/A2 has only trivial H-factors and is Q-trivial.

For u∈W0 and v∈W, delta_v delta_u(a)=delta_u delta_v(a)=0 because delta_v(a)∈A2. Hence delta_u(a)∈U, and since u fixes U and u²=1 its value lies in U[2]=C. It vanishes on A2. The resulting map W0→Hom(A/A2,C) is additive (W0 fixes C) and H-equivariant; the target is H-trivial, whereas W0 is simple nontrivial. Thus it is zero. W0 fixes all of A, proving the lemma. This argument covers cyclic U of order four as well as elementary A and does not assume delta_W² A=0.

## 3. Two exclusions from a nonzero center-action kernel

Assume A has at most one nontrivial H-factor. Section 2 gives a simple summand W0 of W acting trivially on A, and U=A^W is cyclic with U[2]=C. Choose a complementary simple summand W1.

Case I: V^H=0. Given any full-rank w=w0+w1 with wi∈Wi, both components are nonzero rank-one. Take involutory lifts a,b of w0,w1 respectively. By s=0, (ab)^2∈A. Conjugation by a inverts ab and its square, but a fixes A. Therefore (ab)^4=1. By lift-independence every lift over w has fourth power one, a contradiction.

Case II: H acts trivially on V. The entire Q acts trivially on V. Fix u∈W0 and choose a lift r. Its conjugation fixes V and A, so z_r(k) is an order-dividing-two element of A, as before. For every t above an order-four q∈Q, write alpha_t(k)=k z_t(k). Since t acts trivially on V, collection of its fourfold norm gives, in additive notation in A,

    0 = 3 z_t(k) + 2 q z_t(k) + q² z_t(k).

Indeed k^4=1 and the four factors have central discrepancies with total coefficients 3,2,1. The element rt projects to uq, which is also a BAD 2-element (its H component is the same nonidentity involution). It acts on A exactly as t does, since r fixes A, and z_(rt)(k)=z_r(k)+z_t(k). Subtracting the two zero norm expressions and using 2z_r(k)=0 yields (1+q²)z_r(k)=0. Squares q² span W, hence z_r(k)∈U[2]=C for every k. Since z_r is a homomorphism factoring through V, nondegeneracy of the alternating pairing into the one-dimensional C identifies it with conjugation by an element of K. Thus W0 acts by inner automorphisms on K.

For completeness, the following direct argument rules out that outer-trivial summand, as in the general descent of #80. Let L=C_G(K)∩pi^-1(W0). Since W0 is outer-trivial, L maps onto W0, with central kernel A; L is a normal 2-subgroup of G. Conjugation on L factors through Q since K centralizes L; restrict the action to B=W1⋊H, writing beta for it, and form E=L⋊B. For c∈L and a 2-element b∈B choose a lift y over b in G (a 2-element because K is a 2-group). Since all 2-elements of B are BAD, y^4=1, and (c,b)^4 in E equals (cy)^4 in G under the identification of L. Every BAD fiber in E has fourth powers one. Also the good witness x is matched by (c,v) for a suitable c mapping to its W0 component and v∈W1: take y=c^-1 x above v.

For v∈W1, choose a nonidentity involution h∈H fixing v (natural module property). Both h and vh are involutions in B. For d∈L, beta_v(d)d^-1 lies in A since W is abelian. It is central in L. Comparing the fourth powers of (c,h) and (c,vh), both forbidden, gives

    1=(c beta_h(c))²,
    1=(c beta_v beta_h(c))²=(c beta_h(c))² (beta_v(beta_h(c)) beta_h(c)^-1)².

Since beta_h is bijective, (beta_v(d)d^-1)²=1 for every d. Then (c,v)^4=(c beta_v(c))²=c^4 (beta_v(c)c^-1)²=1, since c lies over a rank-one translation or zero. This contradicts the matched good witness. The argument does not assume any split extension in G or invoke the abelian-kernel computation.

Thus either case forces at least two nontrivial H-factors in A.

## 4. Numerical bounds and next obligation

W acts nontrivially on A, so A cannot have only trivial H-factors. Since C is a trivial factor, log2 |A|≥5. If A has two nontrivial factors then log2 |A|≥9.

If H acts trivially on V, dim V≥2 and Section 3 gives log2 |K|≥9+2=11. If V^H=0, then dim V≥4 and Section 3 gives ≥9+4=13. In the remaining case H acts nontrivially and V^H≠0; there is a nontrivial factor of dimension at least four and a trivial factor, hence dim V≥5, which is even and thus ≥6. Here log2 |K|≥5+6=11. These exhaust the cases.

The residual central-derived branch at log2|K|=11 can only have (log2|A|,dim V)=(9,2) with H trivial on V, or (5,6) with H nontrivial and V^H nonzero. In the first case A has exactly two four-dimensional nontrivial factors and C; in the second it has one four-dimensional nontrivial factor and C, and W has nontrivial kernel on A. These are necessary constraints, not constructions.

First unresolved mathematical goal: exclude those two residual composition-factor profiles (or construct a selective extension), and then address larger centers and noncentral derived action. The full class-two global membership test #74 remains undecided here. No claim of full solution.

## 5. Verification and handoff

Exact Python 3.13.5 controls in Lucchini/Research/center_composition_check.py: GF(4) field operations, H-invariance of the trace pairing, transitivity, six explicit Q-center modules (including genuine three-layer actions, cyclic fixed center of order four, and faithful two-factor controls). Checked full W and H multiplication and H-W conjugation on abelian generating sets, and fixed layers and kernels exactly. The one-factor examples have W-action kernel of order 16; the two-factor controls have faithful W-action. Also 4096 central norm-difference tuples over (Z/4)^2 passed. These are identity and sharpness controls, not an enumeration of group extensions or GAP group-library search.

Local Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS. Repository cache, tests and verify.py not run. No formal declaration, graph links, Target/Result, active_route or verifier changes. Independent review #5 required. First formal goal: composition-factor center lemma (inject A2/U into Hom(W,C) and show the annihilator fixes A). Next commands:

    python3 Lucchini/Research/center_composition_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not close #1/#3 or merge before independent review and required checks.
