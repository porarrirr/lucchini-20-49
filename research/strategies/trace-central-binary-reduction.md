# Reduction to a binary relation-module calculation over the trace central extension

Refs #2, #3, #1; exploration, refutation research. Builds on the selective-extension criterion of drafts #17–#20. Paper proof candidate; no Lean verification.

Let D=F4, V=D², H=SL2(D) ≅ A5, W=V⊕V, Q=W⋊H. A GOOD 2-element of Q is a base pair of D-rank two; every other 2-element is BAD. Assume G surjects onto Q with abelian kernel K of exponent dividing 4, all lifts of BAD elements have order dividing 4, and a GOOD lift x has order 8. This is the normalized abelian-kernel case of #18–#20.

## 1. A central quotient preserving the witness

For any BAD element q of order two, take a lift g. In additive notation on K, (kg)^4 = g^4 + (1+q+q²+q³)k in the kernel (conjugation convention can be inverted without changing this norm). Thus 2(1+q)K=0. The action of q on 2K is trivial. BAD involutions generate Q: the coordinate copies of V generate W and the elementary transvections generate SL2(D). Hence 2K is central in G.

Choose a binary linear functional λ:2K→F2 taking x⁴ to 1. Define L=ker(k↦λ(2k)), a G-normal subgroup of K. Then E'=G/L is a central extension of Q by C2 because 2K is central. Every lift of every BAD involution squares into L: g² belongs to K and 2g²=0. The image of x in E' has order four, since x² is in K but not L. Moreover 2L is normal, x⁴ is not in 2L, and G/2L is an extension of E' by the elementary abelian group L/2L retaining the order-eight witness and all BAD order restrictions.

## 2. Identify E'

Let P' be the inverse image of W in E'. In the central extension of elementary abelian W by C2, squares define a quadratic form s:W→F2; its polarization is the commutator form. The form vanishes on rank-deficient vectors by the previous paragraph. In particular it vanishes on each coordinate copy and s(u,v)=B(u,v), with B binary bilinear. For every a∈D, B(u,au)=0. Polarizing that identity gives B(u,av)=B(v,au); the a=1 case gives symmetry, so B(u,av)=B(au,v). Hence B is balanced over D and alternating. It factors through the D-exterior square of V, which is one-dimensional over D; equivalently, B(u,v)=Tr(α det(u,v)) for α∈D. Here α≠0 since the image of x has order four. This yields a nondegenerate commutator form on W, because the determinant-trace pairing on V is nondegenerate.

A central extension of an elementary abelian 2-group by C2 is determined over its base by its square form: choose lifts of a binary basis; their squares and pairwise commutators give the relations, and the resulting normal forms have exactly the required cardinality. Thus P' identifies over W with Pα on triples (u,v,c), multiplication
(u,v,c)(u',v',c')=(u+u',v+v',c+c'+Tr(α det(u,v'))).
The natural H-action ρ on Pα is by its linear action on both coordinates.

Any complement H in Q has split inverse image in E'. Indeed A5 has presentation <s,t | s²=t³=(st)^5=1> (ATLAS https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/A5G1-P1). Every lift of its involution s is an involution. Adjust the lift of t by the central generator to ensure t³=1, and then adjust s by the central generator to ensure (st)^5=1, preserving s²=1. These lifts give a section. This also applies to complements shifted by any W-valued 1-cocycle, because their involutions still have nontrivial H component and are BAD.

Fix such a section, with action β_h on Pα. β_h ρ_h^{-1} fixes W and the center pointwise, and hence is a homomorphism W→C2 on the central coordinate. Nondegeneracy of the commutator form means this automorphism is conjugation by any lift of a unique a_h∈W. Since β and ρ are actions, a_{hk}=a_h+h a_k. Replace the complement in Q by h↦(a_h,h) (characteristic two). It lifts by the preceding splitting argument. Its action on Pα is conjugation by a lift of a_h followed by β_h, i.e. ρ_h, since inner conjugation by a lift of a_h has square one. Consequently E'≅Pα⋊H over Q up to the complement-shifting automorphism. That automorphism fixes W and preserves all GOOD/BAD labels. Rescale one coordinate by α, which also preserves the labels, to identify this with the single trace extension E=P1⋊H.

Thus every selective abelian exponent-four kernel example yields a selective elementary abelian extension of the specific E in #17. This implication is enough: if the latter does not exist then the former cannot exist. The converse need not have abelian composite kernel over Q, so we do not claim equivalence within the abelian-kernel class.

## 3. Smaller binary membership test and relation rank

The existence of an elementary abelian extension of E with a lift of a GOOD order-four element having order eight and all lifts of outside-base order-four elements having order at most four is itself sufficient for a counterexample to 20.49, by #17: a full-exponent subgroup must project onto H=A5 (orders 3 and 5) and contain a rank-full base pair, hence surject onto Q, which needs three generators (Detomi–Lucchini–Roney-Dougal, arXiv:1410.7569). Its exponent is 120.

Choose two order-three generators s,t of H (e.g. (123),(345) in A5; product order five), and z in P of order four. The latter has trace determinant one, so its base pair generates W as H-module, and its square generates the center of P. Thus s,t,z generate E. All such z are equivalent under automorphisms of E preserving GOOD/BAD: for each determinant value SL2(D) is transitive on ordered bases of that determinant, Frobenius exchanges the two trace-one values, and inner conjugation by a suitable element of P toggles the central coordinate, by nondegeneracy.

Use F=C3*C3*Z instead of the free group on three generators. Any candidate extension by an elementary abelian 2-kernel allows order-three lifts of s,t (take the fourth power of a lift of order six if necessary); z can be lifted to order eight. Put R=ker(F→E) and A=R/[R,R]R². The corresponding kernel in the free group on three generators has binary relation rank 1+2|E|. Imposing s³=t³=1 kills the binary cycles corresponding to their right multiplication orbits in E; these cycles have pairwise disjoint edge supports (including the two separate labels), so are independent. Therefore dim A=1+2|E|-2|E|/3=40961. This avoids requiring a separate theorem about free products. Equivalently use the cellular cycle space of the Cayley graph with its s,t 3-cycle boundaries quotiented out.

For each outside-base order-four b∈E choose a word f_b in F mapping to b. Let B be the binary span of all left translates of [f_b⁴] and the norm images (1+b+b²+b³)A for every such b. This is a normal submodule; norm terms handle arbitrary changes of lift. The finite universal quotient (F/[R,R]R²)/B has elementary abelian kernel and all BAD order-four lifts of order ≤4; lifts of elements of E of order ≤2 automatically have order ≤4. The existence of a selective extension of E is equivalent to [z⁴] surviving in A/B: any candidate receives a homomorphism from F using the indicated lifts (surjectivity onto the entire candidate is not needed), and the universal quotient itself is a candidate if the class survives.

This replaces the 61441-dimensional binary calculation over E using three unrestricted generators by a 40961-dimensional one. Compared to the earlier 30721-rank Z/4 test over Q it trades dimension for binary arithmetic and covers additional possibly nonabelian composite kernels. A zero result excludes the normalized abelian case; a nonzero result gives a counterexample, subject to independent checking and formalization. Membership itself remains uncomputed.

## 4. Exact checks and limitations

Python 3.13.5 exact enumeration: all 65536 binary bilinear forms on V×V; rank of constraints B(u,au)=0 is 14, precisely four forms satisfy them, all three nonzero forms nondegenerate. Enumerated all 8192 2-elements of E: 240 good order-four elements, 7200 outside-base order-four elements, 480 outside-base elements of order at most two. No GAP library or global extension search. A separate exploratory full Sylow mod-4 elimination was interrupted before all reference or norm rows; no membership conclusion from it.

Lean/Lake/Elan/GAP absent; git ls-remote failed DNS. Cache, repository tests and verifier not run. No graph/Target/Result/active route changes. Independent review of the central-quotient and complement-shift proof is required. First unresolved goal: compute [z⁴] in the binary relation quotient, with exact reproducible elimination or a dual functional certificate.

Next commands on configured checkout:
    python3 Lucchini/Research/trace_central_reduction_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
