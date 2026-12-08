# Zero-square central covers: descent and two-layer bounds

Refs #3, #1, #18, #79, #88, #94; graph node target, exploration, mathematical research. Paper proof candidate, not Lean verified. The determinant-linear top-power step overlaps concurrent #94; the additional results are descent for split covers, the action constraints for split involution lifts, and bounds on the two abelian kernel layers. No active route change.

## Statement

Let D=F4, H=SL2(D)=A5, V=D^2, W=V^2, Q=W semidirect H. Good and bad 2-elements are exactly those of #18: good means a full-rank matrix in W, all others bad. Suppose G -> E -> Q is a finite extension by a 2-group K=ker(G->Q), with M=ker(G->E) abelian and A=ker(E->Q)=C2 central. Let P=preimage(W) in E and assume P is elementary abelian (the zero-square case). Assume the selective property at a>=3: m=2^(a-1), all bad lifts have m-th power 1, and some good lift has m-th power nonidentity.

1. If E->Q splits, a proper subgroup of G still surjects Q, has abelian kernel M and satisfies the same selective condition at a. Thus the split zero-square cover cannot occur in an exponent-minimal selective G, unconditionally; all selective extensions of this split type are excluded conditional on the abelian-kernel exclusion of #79 (or any independently verified equivalent).
2. After a quotient preserving E and the selective condition at a=3, write M=C4^r x C2^s. A nonzero determinant-linear map D -> 2M has image of dimension d in {1,2} fixed by E. The resulting K has class at most two. Conditional on #79, its image lies in (c-1)M, where c generates A and acts on M. In the nonsplit case, necessarily s>=4 or r>=d+4.
3. If a lift in E of a nonidentity involution of H has order two, then E acts trivially on 2M. In this case necessarily s>=4 and 0 != image(D -> 2M) <= 2M intersect [E,M[2]], conditional on #79. In particular M[2] cannot have an E-invariant direct summand complementing its fixed subspace. These conditions exclude every homocyclic abelian next kernel for this involution-lift case, at all a. No restriction on the original exponent is needed.

## 1. Top-power descent, before compression

Use additive notation in M, put n=m/2, L=nM, and M0=M[n]. Because identity is bad, exp M divides m; L and M/M0 are elementary abelian and the multiplication-by-n map identifies them. The conjugation action on M factors through E. For b in P, any lift y in G has y^2 in M, so its action T_b on M is an involution (possibly trivial). For u in M the elementary collection identity is
    (uy)^m = y^m + n(u+T_b u)
in M. In particular if b lies over a bad element, all these powers vanish, forcing (1+T_b)L=0. In characteristic two this means T_b fixes L. The bad preimages generate P as a binary space: rank-at-most-one matrices span W, and A lies over identity. Thus P acts trivially on L and M/M0.

In the preimage of P in G/M0, the kernel M/M0 is central elementary abelian. The square map q:P -> M/M0 is well-defined, with alternating bilinear polarization given by the commutator. Via the identification with L this is precisely the m-th power of any lift. It is zero over bad matrices and nonzero somewhere over a good matrix. For c in A, q(c)=0 and q(b+c)=q(b)=0 for every bad b; hence polarization with c vanishes on the generating set of bad b, so on P. The map descends to q0:W -> L.

Writing W=V x V, both column summands are bad; q0(u,v)=B(u,v) is F2-bilinear and B(u,lambda u)=0 for all lambda in D. Alternation and polarization give B(u,v)=B(v,u) and B(lambda u,v)=B(u,lambda v) (expand B(u+v,lambda(u+v))=0). If e1,e2 is the natural D-basis, all equal-column terms vanish and cross terms give
    B(u,v)=f(det(u,v)),  f(z)=B(e1,z e2),
with f additive. Thus f:D -> L is nonzero and its image has dimension d=1 or 2. The square map is equivariant for all E; H preserves determinant, so image(f) is E-fixed (P already fixes L). This also proves lift independence of the maximal power for all GOOD fibers.

If E0 <= E projects onto Q, let G0 be its full preimage in G. All bad powers remain bounded, and the good witness survives: choose any lift in G0 of the same good matrix, which has exactly the same m-th power by the formula above. All odd orders of Q are 3 and 5 and the kernel over Q is a 2-group; surjectivity gives witnesses of orders 3 and 5 (take odd parts of lifts). Thus exp G0=exp G. If E0 is a complement to A, G0 is proper with abelian kernel M. This proves the first statement. More generally descent applies to every proper surjective E0.

## 2. Compression and commutator constraint

Every 2-element of E has order dividing four, because its image in H has order dividing two and P is elementary abelian. Quotient G by M[2^(a-3)] (characteristic in M, normal in G). A bad lift y has y^4 in M of order dividing 2^(a-3); a good witness of order 2^a has fourth power of order 2^(a-2), surviving in the quotient with order two. Thus a=3 is preserved as a selective test and E is unchanged. Use the compressed groups from now on: m=4, exp K divides four, M=C4^r x C2^s and L=2M.

For c the central generator of A, let T be its action on M. We already proved 2(T-1)=0, and T^2=1. Hence (T-1)^2=-2(T-1)=0. Since K/M is cyclic, [K,K]=(T-1)M, which lies in M[2] and is centralized by both M and a lift of c. Thus K has class at most two. If a good fourth power survives in G/[K,K], the quotient is still selective with abelian kernel over Q; its bad bounds remain and the good witness survives. Conditional on the fixed-Q abelian exclusion in #79, image(f) <= (T-1)M intersect 2M. In particular T is nontrivial.

## 3. Perfectness and representation dimensions

Q is perfect: H=A5 is perfect and [W,H]=W, since each natural binary module is nontrivial simple. Since E->Q is central with kernel of order two, E' surjects Q; if E' is proper it is a complement to A. By section 1 the nonsplit case has E perfect.

If E has any nontrivial action on a binary space of dimension at most three, its image J is perfect. The image of P is normal of 2-power order, and J/image(P) is a quotient of A5. If the latter is trivial, J is a perfect 2-group and trivial; otherwise 5 divides |J|. But GL_n(2) for n<=3 has no factor 5. Thus all these actions are trivial.

On L=2M, the image of f has dimension d and is pointwise fixed. If r-d<=3 the action on L/image(f) is trivial by the preceding argument, and then the action on L is through a group of upper unitriangular two-block matrices (a 2-group), hence trivial by perfectness. On B=M[2]/2M, dimension s, the action is trivial if s<=3.

The kernel of Aut(M)->GL(2M) x GL(M[2]/2M) is a 2-group. In coordinates C4^r x C2^s, its maps have blocks (I+2U, 2V; X,I) for arbitrary binary matrices U,V,X of sizes r*r,r*s,s*r. These maps are invertible (their induced maps on M/2M are invertible); there are exactly 2^(r*r+2*r*s) of them. Thus if r-d<=3 and s<=3 then the image of perfect E in Aut(M) is a 2-group and trivial. In particular c acts trivially; K is abelian because M is central in K and K/M is cyclic. Conditional on #79 this is impossible. Therefore s>=4 or r>=d+4.

## 4. Split involution lift and the fixed-layer commutator obstruction

If an element of order two in E maps to a nonidentity involution of H, its image in Q is bad. The same collection formula as section 1 (now apply to any order-two b, not only P) implies that this element acts trivially on 2M. Its conjugates do too. The subgroup generated by P and these conjugates is E: modulo P the conjugates generate the nontrivial normal subgroup A5 of the simple group A5, and P is already contained. Therefore all E acts trivially on 2M and on M/M[2].

For clarity this order-two condition does not require the cross-cocycle classification of #88. Choose a lift T0 of (0,h) for an involution h in H. Its square is c^epsilon. Conjugation alpha_h on the elementary abelian P has order dividing two, so (1+alpha_h)^2=0. In coordinates P=W+C2, write alpha_h(w,z)=(hw,z+ell_h(w)), with ell_h linear. Then ell_h vanishes on image(1+h)=ker(1+h) in W (on each natural two-dimensional column h has rank(h-1)=1). For any pT0 mapping to a vector w and h, its square is (1+alpha_h)p+c^epsilon. If that square can be trivial, w must be fixed by h, so ell_h(w)=0 and epsilon=0. Conversely epsilon=0 gives the involution T0 itself. Involutions of H are conjugate, hence this dichotomy is uniform. The split-involution case includes arbitrary cross-cocycles.

Since E acts trivially on L, the preceding two-layer argument now gives s>=4, irrespective of r. In fact put N=M[2], an E-module over F2. For each u in M, the map g -> gu-u takes values in N, and its composite with N -> N/[E,N] is a group homomorphism (the action on coinvariants is trivial). Perfectness forces it to be zero. Hence [E,M] <= [E,N]; in particular (T-1)M <= [E,N]. Conditional on #79 the nonzero image of f lies in L intersect [E,N] intersect N^E. If N^E has an E-invariant complement in N then [E,N] is contained in that complement, a contradiction. This excludes semisimple N, as well as the weaker condition N^E intersect [E,N]=0. In the normalized kernel, r>=d>=1 and s>=4 imply |K|>=128; #83 already gives a stronger unconditional size exclusion at this small boundary. The layer constraint applies regardless of the number of C4 factors, so it is different from an order bound.

If original M was homocyclic of exponent 2^(a-1), its compression is homocyclic exponent four (s=0); if its exponent was lower than 2^(a-1), no good witness could exist because good lifts square into M. Thus all homocyclic M are excluded in the split-involution case, not just a=3.

## 5. Verification and remaining goal

Python 3.13.5: the 76 rank-deficient binary bilinear constraints have rank 14 in 16 variables and the two determinant coordinate forms span the solution space; all 256 pairs checked. The block-kernel test exhaustively checks bijectivity for 2,8,32,256,4096 maps in five small dimension pairs. These are auxiliary checks, not a finite group-library search or a proof of the entire structural argument.

An exploratory run of the local Z/4 norm elimination method of #88 for four zero-square representatives (a,b,epsilon)=(0,0,0),(0,0,1),(1,0,0),(1,0,1) did not certify 1-c in any case. Concurrent #94 provides a general separating functional, so no additional norm membership is claimed here; the route is genuinely different. Overlap with #94 is acknowledged for the determinant-linear square map. The new descent and two-layer constraints rely on the paper argument above, not on completeness of any norm elimination.

First unresolved mathematical goal: in the nonsplit zero-square case with epsilon=0, eliminate the possible fixed subspace in the commutator of M[2] (necessarily s>=4), or construct an actual selective extension; for epsilon=1, handle the larger residual actions on 2M or M[2]/2M. General nonabelian kernels and other crowns remain open. Full fixed-Q class-two test in #74 is also outstanding.

Lean/Lake/Elan/GAP not installed; git ls-remote failed DNS. Repository cache, tests and verify.py not run. No formal declaration or linked edge, no graph change, no selected route, and no issue closure. Independent mathematical review #5 needed. Next commands: python3 Lucchini/Research/zero_square_layers_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. First formal obligation: lift-independent top-power map and descent, followed by the two-layer automorphism kernel lemma.
