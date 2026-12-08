# Central-image center action: polarization of the forbidden norms

Follow-up to center-composition-bound on the same branch; refs #3, #1, #75, #81, #82. Mathematical proof candidate, exploration, graph target. This strengthens the two minimum profiles without claiming a global class-two exclusion.

Use the setup and notation of central-derived-center-composition-bound.md, in the minimal nonabelian quotient, so C=K′ has order two, A=Z(K), V=K/A with nondegenerate alternating pairing b into C, and W acts trivially on V. Fourth powers over W are lift-independent and the square map s:W→V factors through determinant, with image in V^H.

## Lemma

Suppose (w-1)A⊆C for every w∈W (the W-action on A/C is trivial). Then

    s(W) ⊆ V^H ∩ (V^H)^perp.

In particular, if A has exponent two and the restriction of b to V^H is nondegenerate, no selective extension exists. This includes V^H=V and V^H=0.

Proof. Identify C with F2 and use additive notation for A. Define the H-invariant bilinear pairing

    lambda:W × A/C → C, lambda(w,z+C)=(w-1)z.

It is well-defined since C is fixed, and additive in w because W acts trivially on A/C and fixes C. For v∈V^H choose k representing v. Every lift g of an element of Q acts trivially on v, so alpha_g(k)=k z_g with z_g∈A. The map d(q)=z_g+C is well-defined independent of lift, because conjugation by K changes z_g only by C. It is a 1-cocycle into A/C, as follows from z_(g g′)=z_g+g z_g′. Its restriction d_w to W is additive since W acts trivially on A/C, and H-equivariant by the cocycle identity (terms from d(h) cancel).

For a translation lift g the earlier lift-independence calculation gives 2 z_g=0. For a lift t of a pure nonidentity involution h∈H, both t^4 and (kt)^4 vanish. The fourfold norm of k collects to

    0=3 z_t+2h z_t+h² z_t=2h z_t,

since A has exponent at most four and h² acts trivially on A. Thus 2z_t=0. For a lift gt of q=(w,h), z_(gt)=z_g+w z_t also has order dividing two. This is a BAD 2-element, and the same fourfold norm now reduces to

    0=(1+q²)z_(gt),  q²=(1+h)w.

Modulo C the discrepancy is d_w+d_h. Consequently

    lambda((1+h)w,d_w)=lambda((1+h)w,d_h).

The right side is additive in w. Define the bilinear H-invariant form F(w,u)=lambda(w,d_u). Polarizing the preceding identity gives

    F((1+h)w,u)+F((1+h)u,w)=0.

Since h is an involution and F is H-invariant, the second term equals F(u,(1+h)w). Thus F is symmetric whenever its first argument lies in im(1+h). These images, as h varies over nonidentity involutions, span W (rank-one translations are such images). It follows that F is symmetric on all of W.

On the other hand, alpha_g²(k)=k(z_g+w z_g), so, since 2z_g=0,

    b(s(w),v)=lambda(w,d_w)=F(w,w).

In characteristic two the diagonal of a symmetric bilinear form is additive. It vanishes on rank-one translations because s vanishes there, hence it vanishes on W. Since v was arbitrary in V^H, this proves the lemma. If b on V^H is nondegenerate, s vanishes; if A has exponent two every good lift then has fourth power one. QED.

## Minimum-order consequences

At log2|K|=11, the previous note leaves two profiles (log2|A|,dim V)=(9,2) and (5,6). In both, A has exactly one trivial H-composition factor, namely C. Indeed all the other factors required by the bounds have dimension four. Therefore A is elementary abelian: if 2A≠0 it contains C by minimality, and A/A[2]≅2A via doubling gives a second trivial factor in a distinct layer. This contradicts the factor count.

* Profile (9,2): H acts trivially on V, so the lemma excludes the subcase (W-1)A⊆C. Thus a minimum candidate must have genuinely larger W-action image on its elementary center. In particular if A^W=C, the fixed-layer A2 from the earlier note cannot be all of A.
* Profile (5,6): the earlier center module lemma gives A^W=C and A2/C of dimension four, hence A2=A and (W-1)A⊆C. Therefore s(W) lies in the radical of V^H. It is nonzero, since A is elementary and a good lift has order eight. The six-dimensional symplectic module V has exactly one nontrivial four-dimensional H-factor and two trivial factors, so dim V^H≤2. If dim V^H=2, the degenerate alternating restriction would be zero, making V^H totally isotropic. Then V/(V^H)^perp is a second two-dimensional trivial module disjoint in the composition series from V^H⊆(V^H)^perp, requiring at least four trivial factors, contradiction. Thus V^H is exactly a line L, s(W)=L, and its middle section L^perp/L is a simple four-dimensional H-module. A representative k of the nonzero vector of L has k²∈A^Q=C, because all conjugates differ by elementary central elements. This square must be nontrivial for the good witness. In particular the fixed line is nonsingular for the square form on that line.

These sharpen the residual cases but do not eliminate either profile in full. The next obstacle is the higher-layer W action on the rank-nine center in the first profile, or a nonsingular fixed line in the six-dimensional symplectic module in the second.

## Verification

The companion Python script center_norm_polarization_check.py checks all 256 trace-determinant H-invariant bilinear forms obtained from 2×2 coefficient matrices over F4. It evaluates the polarized constraint for every nonidentity involution of H and every pair of the eight F2-basis vectors of W. Exactly 64 forms survive (the off-diagonal coefficients agree) and all have zero diagonal on all 256 W elements; each of the other 192 has a nonzero diagonal. Exact Python 3.13.5, no GAP group search and no extension enumeration. Local Lean and repository checks remain not run, independent review required. No graph/route/target/result change. First formal goal: the displayed bilinear polarization argument. Next command: python3 Lucchini/Research/center_norm_polarization_check.py.
