# Rank-two central-derived kernels: central-cover descent and the square subgroup

Mathematical research, exploration, graph node target, issues #3 and #1. Related #90, #104, #87, #88, #103. All referenced research PRs are candidate evidence, not assumed merged or Lean-verified. This note proves a new structural reduction and a conditional improvement of the minimum-order bound; it does not settle 20.49.

## Setting

Let D=F4, H=SL2(D)=A5, W=M2(D) additively, Q=W semidirect H acting on the left. GOOD 2-elements are full-rank translations, and all other 2-elements (including 1) are BAD. Suppose pi:G->Q is an extension by a finite 2-group K of class at most two and exponent dividing four, with K' central in G. Every BAD lift has fourth power 1, and a GOOD lift x has order eight.

Choose a quotient of least order among quotients over Q retaining the fourth power of this fixed x. This preserves all hypotheses. Every nontrivial G-normal subgroup of K then contains x^4. In the nonabelian case, put C=K', Z=Z(K), V=K/Z. The class-two exponent-four identity implies exp K' divides two (from [a^4,b]=[a,b]^4 and (ab)^4=a^4 b^4 [b,a]^6), hence C is elementary abelian. Centrality and minimality give C=<x^4> of order two. All squares of K are central in K, and the commutator pairing V x V -> C is nondegenerate alternating, so V is an even-dimensional binary space.

The new conclusions are:
1. For **every** such minimal nonabelian extension, 2Z is either zero or C.
2. If dim V=2, the quotient G/Z has a central kernel V over Q. Conditional on the nonzero-square central C2-cover exclusion of #87/#88 (and their abelian-kernel dependency), every translation lift squares into Z. Consequently 2Z=C, K^2=Phi(K)=C and K is isomorphic to (D8 central product C4) x C2^s, where the amalgamated center has order two.
3. The center composition-factor bound of #90 implies s>=8 in case 2. Thus log2|Z|>=10, log2|K|>=12. Together with #90 and #104 this raises the least-order lower bound for the central-derived class-two exponent-four branch from 2^11 to 2^12 (|G|>=62,914,560). This is conditional on the cited exclusions, not an unconditional bound on all class-two kernels, and not a proof of the target.

## 1. Doubling the center is G-central

Write Z additively. Conjugation on Z factors through Q. For a BAD involution q in Q choose t above it; t^2 belongs to K and t^4=1. Write T for the action of t on Z. Because K centralizes Z, T^2=1. The BAD condition on zt for arbitrary z in Z gives

    0 = (zt)^4 = z+Tz+T^2z+T^3z = 2(z+Tz)

where the equality is expressed in the additive center after removing t^4=1. Since exp Z divides four, this implies T fixes 2z for every z. The rank-one translations and the pure nonidentity involutions of H are BAD involutions. Rank-one matrices span W, and the involutions generate the simple group H=A5. Therefore they generate Q, and all of G centralizes 2Z.

The subgroup 2Z is elementary abelian. If nonzero, every one-dimensional subgroup of it is G-normal and contained in K, hence contains x^4 by minimality. It follows that 2Z=C. This argument does not require V of dimension two or any determinant identity.

## 2. Rank two forces a zero-square central cover

Assume dim V=2. The G-action on V factors through Q since K acts trivially on K/Z. Q is perfect: H is perfect, and [H,W]=W by simplicity and nontriviality of each of the two natural modules. GL_2(2)=S3 is soluble; any perfect subgroup is trivial. Consequently Q acts trivially on V. This avoids the mixed-norm assumption in the rank-two argument.

In N/Z, where N=pi^-1(W), the kernel V is central elementary abelian and the quotient W elementary abelian. Thus the square of a lift defines a well-defined quadratic map

    sigma: W -> V,     sigma(w)=y^2 Z  (pi(y)=w).

Indeed, changing y by a lift of an element of central exponent-two V does not change its square modulo Z. Every nonzero rank-one translation w is the square of a BAD order-four element q in Q: write w=a b^T with a,b nonzero, choose a D-linear form ell with ker ell=Da and c with ell(c)=1, and let h=1+a ell. Then h is a nonidentity involution of H, and (c b^T,h)^2=(w,1). A lift t of q satisfies t^4=1; t^2 is an involutory lift of w. Thus sigma vanishes on rank-one translations and zero. Polarization as in #82 gives sigma(w)=L(det w) for some F2-linear L:D->V: writing w by columns (a,b), the square map is bilinear in the two columns since it vanishes on each column subspace; the relation B(a,lambda a)=0 yields B(a,lambda b)=B(lambda a,b) and symmetry by polarization. Expanding in a D-basis then yields the determinant factorization. Only well-definedness of sigma is needed for the next step.

Suppose sigma(w) is nonzero for some w. Choose a line U in V not containing sigma(w) (there are exactly two choices). Its preimage A in K is G-normal since V is G-trivial. It is abelian: the commutator form on V vanishes on a one-dimensional subspace, and Z is central in K. We have a tower

    G -> E=G/A -> Q,

with abelian 2-kernel A in the first map and central kernel K/A=C2 in the second. The translation square map of E is the composite of sigma with V->V/U, which is nonzero by construction. The original G still has exactly the original BAD constraints and GOOD order-eight witness; no quotient of G has been substituted as a witness. This matches the precise hypotheses of #87/#88, which exclude every nonzero-translation-square central C2 cover with abelian next kernel. Their results are conditional on the fixed-Q abelian-kernel exclusion (#79/#36/#52/#66 etc.). Hence sigma must be identically zero, conditional on those candidate results.

This is a reduction to the previously checked nonzero-square cover cases, not a new run of their large norm computations. In particular the zero-square nonsplit cases of #94/#103 are not assumed excluded. Since x is a translation lift, sigma=0 implies x^2 is in Z, and x^4 in 2Z is nonidentity. Section 1 gives 2Z=C. This excludes an elementary center for any rank-two minimum, regardless of the size of that center.

## 3. Determine the kernel structure

Still assume dim V=2 and the preceding conditional conclusions. For k in K and g in G, triviality of V gives k^g=k z for z in Z. Thus

    (k^2)^g = k^2 z^2  in k^2 C.

As C is central, the map g -> (k^2)^g (k^2)^(-1) in C is a homomorphism (up to order of the factors, immaterial in C). It is trivial on K since k^2 lies in Z, so factors through the perfect group Q. It is therefore trivial. Every square of K is G-central and has order dividing two. By minimality all nonidentity such squares equal the generator of C. Since 2Z=C, this proves K^2=C and Phi(K)=K^2 K'=C.

The invariant factor decomposition of Z is C4 x C2^s because its subgroup 2Z has order two. Choose z in Z of order four with z^2 generating C. Lift a symplectic basis of V to a,b in K. Multiplying a or b by z if needed changes its square by C and does not change its image in V. We can therefore arrange a^2=b^2=1 and [a,b]=z^2. The group generated by a,b is D8 (its product ab has order four and its center is C). It intersects Z in exactly C by the nondegenerate basis, and K=<a,b>Z. A complementary elementary factor of Z then splits off in K. This establishes the abstract isomorphism

    K = (D8 *_{C2} C4) x C2^s.

This is an internal kernel decomposition, not a claim that the extension by Q splits, or that the elementary direct factor is G-normal.

## 4. Improved minimum bound and remaining profiles

The center composition-factor lemma and H-trivial V case of #90 imply at least two nontrivial H-composition factors in Z. Each has binary dimension at least four, since A5 cannot act nontrivially on a simple binary module of dimension <=3. The factors 2Z=C and Z/Z[2] (isomorphic to 2Z by doubling) are two distinct trivial factors in the Q-composition series, since 2Z is contained in Z[2]. Hence log2|Z|>=4+4+1+1=10. Equivalently s>=8, proving |K|>=4096 for rank two.

In particular the profile (log2|Z|,dim V)=(9,2) at |K|=2048 cannot occur. #90 says that any minimum at that size has either (9,2) or (5,6); #104 excludes (5,6). With the existing abelian exclusion to ensure a nonabelian minimum, the entire central-derived class-two exponent-four subclass therefore requires |K|>=4096, |G|>=15360*4096=62,914,560. No restriction here is imposed on arbitrary noncentral derived actions, exponent-eight kernels, or higher nilpotency class.

The next rank-two case (10,2) has precisely Z=C4 x C2^8 and K=(D8 * C4) x C2^8. All three index-two abelian subgroups of K containing Z are normal in G and have type C4 x C2^9 (each is generated by Z and a lift of the line, which may be made an involution). Each produces a zero-square central C2 cover over Q. A fixed lift of a pure H involution has square in K; choose a line containing its image in V (any line if zero). That cover has an involution over H and meets #103 section 4. This is an explicit remaining class of nonsplit extensions, not excluded by that section's s>=4 requirement. The next obligation is to apply the zero-square commutator-residual test of #94/#103 simultaneously to the three covers or settle their extension classes by cohomology; also examine larger-dimensional V and the noncentral-derived branch.

## 5. Evidence and handoff

The local Python 3.13.5 controls in Lucchini/Research/rank_two_central_derived_check.py passed: 3840 determinant/line controls; 2+6+28+44 involutory automorphisms of four abelian groups; all pairs and all three maximal abelian preimages in explicit central-product kernels of orders 16,32,64,128. These test the finite identities and kernel structure, not actual selective extensions or the full candidate proof. No GAP library coverage or search. Executed source git blob e1f49b3748c068aaaff1f8bde1e2d4d55c633ccb.

Lean/Lake/Elan/GAP unavailable in this environment; git ls-remote failed with Could not resolve host: github.com. Repository cache, tests and verifier NOT RUN. No Lean declaration or graph promotion. Independent mathematical review #5 is needed, including the dependencies #87 (a0b37bae33a2110ee0ec72eba3e5ded0dd381db0), #88 (32 reported norm cases), #90 (center composition bound), #104 (8222f378cdbf99a36f2e5672ed5e19452d12f8cd) and their dependencies. First formal goal: BAD involution norm fixes doubles of the center. Next:
    python3 Lucchini/Research/rank_two_central_derived_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Target, Result, graph, STATUS, active route and verifier unchanged. No issue closed; no complete proof/refutation.
