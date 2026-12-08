# Compare BAD norms with a center-trivial crown translation

Mathematical research, #3 and #1 (target, exploration). Builds on #80, #82, #83, #90 and #95. New delta: remove the assumption that H acts trivially on K/Z(K) from a center-trivial-summand descent, under a specific center-action hypothesis. In particular exclude the (5,6) minimum profile left by #90. No claim about the (9,2) profile or the full conjecture.

## Setting and claim

Let D=F4 (the proof of the first claim works over any finite field D of characteristic two), H=SL2(D), W=M2(D) additively, Q=W semidirect H with H acting on the left. The GOOD 2-elements are full-rank translations; all other 2-elements are BAD, including identity. Suppose pi:G→Q is a finite extension with a nonabelian 2-kernel K of class two and exponent dividing four. Every BAD lift has fourth power 1. Write Z=Z(K), C=K', V=K/Z, and assume C is central in G and has order two.

**Claim.** If W acts trivially on Z/C, the subgroup of elements of order dividing two in Z^W equals C, and a nonzero H-submodule U of W centralizes Z, then every lift of every translation has fourth power 1. In particular no selective order-eight witness exists. Z need not be elementary abelian, and the H-action on V need not be trivial, semisimple, or have a nondegenerate fixed-space pairing.

## 1. Mixed-norm preliminary

C is elementary abelian and every square of K is central, by the class-two power identity (ab)^4=a^4 b^4 [b,a]^6. Hence V is elementary abelian and its commutator pairing b:V×V→C is alternating and nondegenerate. All actions on V and Z factor through Q.

For a lift t of a BAD order-four element of Q, let beta=conj(t) and A its action on V. Since t^4=(kt)^4=1 for all k, the fourfold norm N_beta(k)=k beta(k) beta²(k) beta³(k) vanishes. Collecting the norm of a product yields the central mixed defect b(v,(A+A³)u)=0 for every u,v: the multiplicities of the index differences 1,2,3 are 3,2,1, and beta preserves b since C is G-central. Nondegeneracy implies A²=1. Every rank-one translation is the square of a BAD order-four element: write the matrix as a b^T, choose ell with kernel Da and c with ell(c)=1, then h=1+a ell is an involutory transvection and (c b^T,h)^2=(a b^T,1). Rank-one translations span W. Consequently W acts trivially on V.

Write M=Omega_1(Z) (the elements of order dividing two), an F2-space. For w in W let D_w=(w-1)|M. The assumption on Z/C implies im D_w lies in C; W fixes C, so D_w D_v=0 and D_(w+v)=D_w+D_v. The fixed space M^W is C by hypothesis.

## 2. New comparison with arbitrary H-action on V

For u in U choose a lift r. Its conjugation alpha fixes V and Z, so alpha(k)=k delta_r(k) with delta_r(k) in Z. This deviation is a homomorphism, vanishes on Z, and thus defines a linear map d:V→M (V has exponent two). Changing r by an element of K changes d by a map to C. Accordingly bar d_u:V→M/C is independent of lift. The family u→bar d_u is additive, and bar d_(hu)=h bar d_u h^(-1) by conjugating the chosen lift. This does not require V to be H-trivial.

Fix any nonidentity transvection h and any w in W. Put q=(w,h), choose a lift t and set beta=conj(t). Its action A on V equals h and A²=1; its action B on M equals (1+D_w)h. Both q and (u+w,h) are BAD 2-elements, so both t and rt, and every K-multiple of them, have fourth power one. Set gamma=alpha beta. If v=kZ, expand gamma^i(k)=beta^i(k) z_i with z_i in M. The central correction satisfies
    z_0=0, z_(i+1)=d(A^(i+1)v)+B z_i.
Here alpha fixes M, and d is evaluated on the coset in V, so the recursion is valid even when beta acts nontrivially on V. Summing the central corrections for i=0,1,2,3, the difference between the two vanishing fourfold norms gives
    0=(B+B²)d(Av)+(1+B)d(v).                 (1)

Repeat with w=0 and subtract. On M, h²=1, h fixes C, and D_(hw)=h D_w h=D_w h. Thus
    B²=1+D_w+D_(hw),
    (B+B²)-(h+1)=D_w h+D_w+D_(hw)=D_w,
    (1+B)-(1+h)=D_w h.
The difference in (1) is therefore
    D_w(d(hv)+h d(v))=0                     (2)
for every w,v. Since M^W=C, (2) says bar d_u(hv)=h bar d_u(v). Transvections generate H, so bar d_u is H-linear. By family equivariance, bar d_(hu)=bar d_u for every h. The natural H-module is irreducible nontrivial over F2 (H is transitive on nonzero natural vectors), and W is two copies of it; hence [H,U]=U. The additive family is zero.

It follows that each r above U acts on K by a central deviation d:V→C. Because C has order two and b is nondegenerate, the map V→Hom_F2(V,C) induced by b is an isomorphism. Thus d is realized by conjugation by an element of K. In other words **U acts by inner automorphisms on K**, despite no assumption about the H-action on V.

## 3. Direct exclusion of this outer-trivial summand

For completeness, reproduce the norm descent of #80/#90. Choose a simple summand U0 contained in U and a complementary summand W1 in W. Put L=C_G(K) intersect pi^(-1)(U0). Since U0 acts inner, L maps onto U0 with kernel Z; L is a normal 2-group. Let B0=W1 semidirect H. Conjugation on L factors through Q since K centralizes L, defining an action beta_b of B0 on L. Form E=L semidirect B0 with the natural map onto Q.

If b is a 2-element of B0, choose a lift t in G. It has t^4=1 since all 2-elements in B0 are BAD. For c in L, the standard product collection gives (c,b)^4 in E equal to (ct)^4 in G under identification of L. Therefore all BAD fourth powers vanish in E. Any GOOD witness x in G is matched by (c,v) in E: take c in L over its U0 component and t=c^(-1)x over its W1 component v. Both lifts are 2-elements because K is a 2-group.

For each v in W1 choose a nonidentity h in H of order two fixing v (the natural module has this property, even for v=0). Both h and vh are involutions of B0. For any c in L their BAD fourth powers imply
    1=(c beta_h(c))²,
    1=(c beta_v beta_h(c))².
Since beta_v(d)d^(-1) belongs to Z and is central in L (W is abelian), comparison and surjectivity of beta_h give (beta_v(d)d^(-1))²=1 for every d in L. Now
    (c,v)^4=(c beta_v(c))²=c^4 (beta_v(c)c^(-1))²=1
since c lies over a rank-one translation or zero and so c^4=1. This contradicts any matched GOOD fourth-power witness. This proves the claim without relying on the abelian-kernel certificates.

## 4. Eliminate the center-size 32 minimum profile for F4

Suppose there is a selective order-eight extension in this central-derived class-two branch. Minimize group order among such extensions, allowing quotients by normal subgroups of K. If the minimum has abelian kernel the following reduction does not apply; conditional on the independently reported fixed-Q abelian exclusion, it is nonabelian. Every nonzero normal subgroup of G contained in K must contain x^4 for a fixed GOOD order-eight witness x, since otherwise quotienting preserves all BAD conditions and the witness, and preserves the class/exponent/central-derived hypotheses. In particular C=K' is a single central C2, and all nonzero Q-invariant subgroups of Z contain C.

As in #82/#90, W cannot centralize Z. Otherwise each lift g over W acts trivially on V and Z, so its deviation K→Z factors through V and has order dividing two. Its conjugation squares to the identity, giving g² in Z. All squares of P=pi^(-1)(W) are then central in P, which makes P class at most two with commutator exponent at most two. Its fourth-power map is multiplicative, kills K and all rank-one lifts generating P modulo K, and hence kills P. Contradiction.

Now assume |Z|=32. Every nontrivial simple F2[A5]-module has dimension at least four, since A5 is simple and GL_d(2) has no factor 5 for d≤3. For an abelian 2-group all composition factors of its Q-invariant filtration are elementary abelian and W acts trivially on each simple factor (normal 2-group fixed-space argument). If all H-factors are trivial then H acts trivially: automorphisms inducing identity on an invariant composition series with order-two factors form a 2-group, and H=A5 is perfect. In turn W acts trivially because [H,W]=W. Therefore Z must contain exactly one nontrivial H-factor of dimension four, and its remaining factor is the central C.

The fixed subgroup Z^W contains C. If it contains the nontrivial factor, then it equals Z by counting composition factors, contrary to W moving Z. Thus Z^W=C. The quotient Z/C is the four-dimensional nontrivial simple H-module (it is elementary abelian by simplicity) and W acts trivially on it: its W-fixed space is nonzero by the 2-group orbit-counting argument and H-invariant. Therefore w→(z+C↦w(z)-z) is an additive H-equivariant map W→Hom_F2(Z/C,C), a target of dimension four. Its kernel has dimension at least four and contains a simple crown summand, centralizing Z. Moreover Omega_1(Z)^W=C. All hypotheses of the new claim hold. This excludes |Z|=32 **for every V**, not just the dimension-six V in #90.

Consequently, assuming the least-order reduction and the bounds of #90 (and, where needed, the reported abelian exclusion), a minimum central-derived nonabelian selective kernel of order 2^11 cannot have the profile (log2|Z|,dim V)=(5,6). The (9,2) profile remains possible under the arguments so far. More generally the center of a minimum must have order at least 64; this alone does not raise the overall 2^11 kernel bound. Do not interpret this as excluding all class-two kernels or as a final answer to 20.49.

## 5. Verification and next obligation

Python 3.13.5 exact control in Lucchini/Research/center_norm_comparison_check.py: nonabelian class-two group on six generators, elementary center of dimension five, all pairwise generator commutators equal a central involution, a nontrivial involutory generator permutation on V, and F4 trace-determinant shears on the center. Checked separation, B² identity, and 30,720 exact fourfold norm differences and their reduction (2). The examples test the collection identity, not actual selective extensions, and do not constitute GAP coverage or Lean verification.

Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS (Could not resolve host: github.com). Cache, repo tests and verifier not run. No formal declaration or graph change. Independent mathematical review #5 required. First unresolved mathematical goal: rule out the remaining (9,2) center profile from #90, especially center actions with nontrivial W action on Z/C or faithful action on Z. Also remove centrality of K' or decide the universal class-two membership test. First formal goal: the fourfold norm comparison with arbitrary involutory action on V, and its subtraction identity (2).

Next commands:
    python3 Lucchini/Research/center_norm_comparison_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target/Result, graph, active-route or verification changes. Do not close #1/#3 or merge without required checks.
