# Irreducible Frattini modules and top-power obstruction

Mathematical research, refs #3, #1, #18, #63, #72, #83. Graph target, exploration, candidate only. Let D be a finite characteristic-two field, H=SL2(D), W=M2(D) (left action), Q=W⋊H. A selective extension G→Q has finite 2-kernel K, m=2^(a−1)≥4, all BAD lifts (rank≤1 translations and all other 2-elements) of m-th power 1, and a GOOD lift of order 2m. Then exp K=m: identity is BAD and a GOOD lift x has x²∈K of order m. Write P for the preimage of W, Φ=Φ(K), V=K/Φ. P is a normal 2-group.

## 1. General top-power homomorphism criterion

Suppose f:K→K, k↦k^(m/2) is a homomorphism. Its image U is elementary abelian (all image elements have square 1), f kills Φ, and f is G-equivariant. If W acts trivially on U and U^H=0, the extension is impossible. In fact ker f is normal in G, and in P/ker f the kernel U (identified through f) is central with elementary abelian quotient W. Squaring gives a well-defined H-equivariant quadratic map q:W→U, q(w)=f(y²)=y^m for any lift y of w. It is zero on every rank≤1 matrix.

Here is the determinant factorization, valid for arbitrary additive F2-vector-space target U. A quadratic map zero on each column summand has q(u,v)=B(u,v), where B is F2-bilinear by polarization. Vanishing on dependent columns gives B(u,λu)=0 for every λ∈D. Polarizing in u yields B(u,λv)=B(v,λu); the case λ=1 gives symmetry, hence balance over D. Thus B is D-balanced alternating and factors through the D-exterior square of D², with an F2-linear map L:D→U. Explicitly B(ae1+be2,ce1+de2)=L(ad+bc), where L(t)=B(e1,te2). Consequently q(w)=L(det w). H preserves determinant, so every q(w) lies in U^H. The GOOD witness contradicts U^H=0.

In particular this rules out every such kernel with a nontrivial irreducible V, since f is nonzero (x² has order m), induces an isomorphism V→U, and a normal 2-subgroup W acts trivially on an irreducible F2[Q]-module (its fixed space is nonzero and Q-invariant). H cannot act trivially on a nontrivial irreducible Q-module on which W acts trivially.

## 2. Exponent-four kernels without class assumptions

Assume m=4 and W fixes V, not necessarily Φ. In P/Φ the kernel V is central and squaring gives a well-defined H-equivariant quadratic q(w)=y²Φ. For each rank-one w, choose a nonidentity transvection h whose image equals its column line. Then w=(1+h)v for some v∈W, so (v,h)²=(w,1). If t is a lift of (v,h), BAD implies t⁴=1. Thus q(w)=1 in multiplicative notation. The previous determinant argument implies q(W)⊂V^H.

In particular if V is nontrivial irreducible, x²∈Φ, so Φ has exponent 4. This excludes every class-at-most-two exponent-four K with such V: in class two, (kl)^4=k^4 l^4[l,k]^6 implies commutator exponent at most two, and squares are central involutions. Hence Φ is elementary abelian, contradicting |x²|=4. This does not assert that Φ of an arbitrary exponent-four 2-group is elementary.

## 3. All class-two kernels with the natural generator module

For arbitrary m≥4 and class≤2 K, put C=[K,K]. The class-two power formula at m gives exp C | m/2 (since exp C | m and binom(m,2) has 2-adic valuation v2(m)-1). Thus f(k)=k^(m/2) lies in the elementary abelian central subgroup Ω1(Z(K)). It need not be a homomorphism. However it factors as a quadratic map F:V→Ω1(Z(K)). Indeed the power formula for m/2 gives bilinear cross defect [l,k]^binom(m/2,2), valued in central involutions; replacing either argument by an element of Φ=K²C makes this defect trivial because [K,Φ]≤C². The generators of Φ are squares and commutators, all killed by f; the defect on Φ is trivial, so f kills all Φ and is constant on its cosets. This proves the asserted factorization and quadraticity.

Assume now D=F4 and V is the natural four-dimensional F2-module D² for H, inflated through Q→H. As W fixes V, the quadratic q:W→V of §2 is defined for every m (only its rank-one vanishing used m=4). For all w we have F(q(w))=y^m, independently of the lift. Thus F(q(w))=0 for rank≤1, but F(q(w0))≠0 for some rank-two w0.

The companion exact binary calculation shows that every H-equivariant quadratic q:W→V with q(0)=0 is linear, and is of the form q(u,v)=a u+b v, a,b∈F4. In detail each coordinate is a linear combination of the 36 squarefree monomials X_i and X_i X_j (i<j) in eight bits. The 144 binary coefficients satisfy 288 linear equations by equivariance under the two generating matrices, checked on the eight basis vectors and their 28 pair sums. These test points determine a quadratic map; the generator matrices generate all 60 elements. Exact Gaussian elimination gives nullity four. The four obvious maps u, ωu, v, ωv are independent, so exhaust the space. If q is nonzero, its restriction to a single column is surjective, so F vanishes identically on V by the BAD condition. If q=0 the GOOD condition already fails. Hence no selective extension with class-two K and natural V, for any exponent.

An additional general corollary of §1: if class≤2 K and exp C divides m/4 (m≥8), then f is a homomorphism by the same power formula. Consequently nontrivial irreducible V is excluded without restricting its isomorphism type. In particular for m≥8, Φ central in K forces C exponent at most two, so the criterion applies.

## 4. Small Frattini subgroup refinement of #83

For fixed D=F4, suppose V is nontrivial irreducible and |Φ|≤16. We show that Φ is central in K and fixed by P. Q is perfect, and any nontrivial quotient of Q has order divisible by 5: H=A5 simple, and killing H kills [H,W]=W. A non-elementary 2-group Φ of order at most 16 has generator rank≤3. Its automorphism group has order prime to 5 by the Burnside basis theorem and GL_d(2), d≤3. The same holds for elementary Φ of dimension≤3. Let J be the conjugation image of K on Φ and L that of G. L/J is a quotient of Q, so L=J. If J≠1, the induced surjection V→J/Φ(J) is G-equivariant, with nonzero trivial target action since L=J acts by inner automorphisms of J. This contradicts nontrivial irreducibility. Thus G centralizes Φ in these cases.

If Φ is elementary abelian of dimension four and L/J is trivial, the preceding argument still applies. Otherwise 5 divides |L|, and L acts irreducibly on Φ: any proper invariant subspace gives two factors of dimensions at most three and a 2-group kernel, impossible for an image with order divisible by 5. The normal 2-subgroup P has nonzero fixed space and hence acts trivially. Therefore Φ is central in K in all cases, and class≤2 follows. If m=4 use §2; if m≥8 use §1 and the last corollary of §3. Thus no selective extension with nontrivial irreducible generator module and |Φ|≤16. In particular d(K)=4 and |K|≤256 is impossible for a nonabelian kernel: its generator action is either trivial or irreducible, because GL_d(2), d≤3, has no factor 5, and a reducible four-dimensional image of perfect Q would be trivial. If the action is trivial, Burnside basis gives G→Out(K) a 2-group image, hence trivial, and the centralizer descent of #80/#83 excludes it (or directly, C_P(K) maps onto W with central kernel Z(K), class≤2 and commutator exponent≤2; m-th powers are multiplicative there and vanish on rank-one lifts and Z(K)). This does NOT exclude d≥5 kernels of order 256.

## 5. Exact obstruction to generalizing the quadratic step

The natural-module calculation cannot be applied unchanged to the four-dimensional Hermitian-matrix module T (Steinberg model): H acts by X↦h X h†, where † means transpose with Frobenius square. For W=(u,v), define q(u,v)=u u†+v v† and F(X)=det X∈F2. Both are quadratic over F2 (F2-valued determinant in Hermitian coordinates), q is H-equivariant, and F(q(w))=det(w)^3: zero for every BAD translation, one for every GOOD translation. Thus the abstract quadratic constraints of §3 alone do not eliminate T. This is not an actual group extension or counterexample to 20.49; additional group constraints must be used. The script also enumerates the 16 equivariant quadratic maps to T and finds 10 admitting a scalar quadratic detector, without requiring that detector to come from a group.


## 6. Stronger exclusion: all irreducible class-two Frattini modules

The apparent Hermitian obstruction in §5 can be removed by retaining an actual group-lift order constraint discarded in §3. This strengthens the natural-module result to every nontrivial irreducible V, for any characteristic-two field D; the computation is no longer needed for the exclusion.

Keep K class at most two, F:V→Ω1(Z(K)) the quadratic top-power map constructed in §3, and let B_F denote its polarization, a G-equivariant alternating bilinear map. Put R=rad B_F and S={v∈R:F(v)=0}. Both R and S are G-invariant subspaces: on R, F is linear. For a rank-one translation w, choose a BAD element b=(v,h) with b²=w as in §2 and a lift t of b. Then t^m=1, so t⁴∈K has order dividing m/4 (including m=4). When W fixes V, the well-defined square map q of §3 satisfies q(w)=t⁴Φ. Consequently
* F(q(w))=(t⁴)^(m/2)=1;
* B_F(q(w),kΦ)=[k,t⁴]^binom(m/2,2)=1 for every k∈K, because K is class two and [k,t⁴] has order dividing m/4, while binom(m/2,2) is a multiple of m/4.

Thus q(w) belongs to S for every rank≤1 w. Since S lies in the radical and F kills S, F descends to a quadratic map on V/S. The H-equivariant quadratic map q mod S vanishes on rank≤1, so by the determinant factorization in §1 its image lies in (V/S)^H. The GOOD witness has F(q(w0))≠0 and therefore q(w0)+S≠0. This proves the following stronger necessary condition:

**If K has class at most two and W acts trivially on V=K/Φ(K), then (V/S)^H must be nonzero for a selective extension, where S=rad(B_F)∩ker F. In particular V must have a trivial H-composition factor.**

If V is nontrivial irreducible as Q-module, W acts trivially on V and V is nontrivial irreducible for H, so no such factor exists. This excludes all class-two kernels with nontrivial irreducible generator module, at every m, including the Hermitian/Steinberg module; no central Φ or small-kernel hypothesis is required. In the Hermitian example of §5 the determinant polarization is nondegenerate and q is nonzero on rank-one matrices, so it violates precisely the new radical constraint. It remains a valid obstruction to the *weaker* argument only.

More generally, if W does not fix V, the subspace S is still defined and the rank-one constraint still applies to the specific square of a lift t of a BAD order-four element. In G/Φ, varying t by k∈K changes t⁴Φ by (1+b+b²+b³)(kΦ), with b acting on V by conjugation. Every such fourth power also has order dividing m/4 in K, hence the norm operator 1+b+b²+b³ vanishes on V/S. This connects the stronger reduction to #48/#72 without asserting that their computed relations are sufficient. The next obstacle is the action of W on V/S and possible trivial H-composition factors.

## Verification / handoff

Python 3.13.5 exact bit computations: nullity four in both modules; 0/16 natural maps and 10/16 Hermitian maps admit a scalar quadratic detector; explicit Hermitian identity checked on all 256 W elements and 15360 action values. These are finite checks of auxiliary identities, not a search of finite groups or verification of the paper proof. No GAP enumeration. Lean/Lake/Elan/GAP unavailable, direct git DNS failed; repository cache/tests/verifier not run. No graph or Target/Result edits; no formal/linked promotion. Independent review #5 required.

First remaining goal: for class-two K with reducible V, handle W-action on V/S and the possible H-fixed square-image there; then general higher-class kernels. The Hermitian irreducible branch is excluded by §6. A useful next formalization is the general determinant-factorization lemma of §1, followed by the top-power criterion. Reproduce: python3 Lucchini/Research/irreducible_frattini_quadratic_check.py; on configured checkout lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. Do not close #1 or #3.
