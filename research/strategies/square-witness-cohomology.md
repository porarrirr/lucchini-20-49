# Square witnesses inject into complement cohomology; a class-three reduction

Refs #1, #3, #18, #82, #89, #90, #95, #99. Mathematical research, exploration, graph node target. Paper proof candidate; no Lean verification. This goes beyond the fixed-space radical constraint by attaching a nonzero cohomology class to each nonzero determinant square coordinate and bounding the class of the preimage of the base.

## Statement

Let D be a finite field of characteristic two, H=SL2(D), W=M2(D) additively, Q=W semidirect H with the left action. Let pi:G->Q have finite 2-group kernel K of class at most two and exponent dividing four. Write P=pi^-1(W), Z=Z(K), C=[K,K], V=K/Z, U=Z/C. Assume Z is elementary abelian, C is contained in Z(G), W acts trivially on U, and every lift of every BAD 2-element (anything except a full-rank translation) has fourth power one. No abelian-kernel certificate is assumed.

Then:
1. W acts trivially on V. The translation square map sigma(w)=x^2 Z is well-defined and has the form L(det(w)) for an additive map L:D->V^H, as in #82/#95.
2. For every v in S=im L, the connecting cocycle r(v):Q->U attached to a representative k of v restricts to zero on W (as a cocycle, not merely as a class). Every translation fourth power lies in C.
3. P/C has class at most two, its derived subgroup has exponent at most two, and P has class at most three. In particular a central-commutator selective extension with these hypotheses is not an arbitrary class-seven preimage.
4. If G is perfect, or more generally K<=Phi(G), the map S->H^1(H,U), v-> [r(v)|H], is F2-linear and injective. Hence dim S<=dim H^1(H,U). If H^1(H,U)=0, no selective order-eight witness exists.
5. For D=F4, if U has an H-stable filtration with all factors trivial or the deleted five-point permutation module, then H^1(H,U)=0. More generally, for a filtration with factors of these types and n copies of the natural module D^2 over F2, dim H^1(H,U)<=2n. This is an exact restriction on the composition types in the center quotient, not a claim that the surviving types are realizable. We need no classification of all F2[A5]-modules for this conditional statement.

## 1. Mixed norm and determinant square map

Class-two collection with exp K|4 gives exp C|2 and K^2<=Z. Thus V is elementary abelian with nondegenerate alternating commutator pairing b:V x V->C. For any BAD lift y of an order-four element q, alpha=conj(y), both y^4 and (ky)^4 vanish. The mixed central correction from the norms of k,l,kl is b(v,(alpha+alpha^3)u)=0 on V, since C is G-central. Nondegeneracy forces alpha^2=1 on V. Each nonzero rank-one w is a square q^2: choose a transvection h with image(1+h)=ker(1+h) equal to its column line, and choose a with (1+h)a=w. Then (a,h)^2=w. Rank-one matrices span W, so W acts trivially on V. Moreover each nonzero rank-one translation has an involutory lift, namely the square of any lift of this BAD q (whose fourth power is one).

In P/Z, the central elementary abelian kernel V and elementary abelian quotient W give a well-defined quadratic square map sigma:W->V, with its polar equal to the commutator of lifts. It is zero on rank-one matrices by the involutory lifts. For columns u,v, sigma(u,v)=B(u,v) for an F2-bilinear B because it vanishes on both axes. The identities B(u,lambda*u)=0 for all lambda in D imply symmetry and D-balance by polarization. Expanding in a D-basis e1,e2 gives B(u,v)=L(det(u,v)), where L(d)=B(e1,d*e2). H-equivariance and determinant invariance imply im L<=V^H. These are the preceding known reductions, included to specify the assumptions exactly.

## 2. New vanishing of the W restriction

For any v in V^H, W also fixes v. Choose k in K with kZ=v. For q in Q choose any lift g and define

    r_q(v) = (g k g^-1 k^-1) C in U.

This is independent of g since changing a lift changes the deviation by an inner commutator in C. It is a 1-cocycle: r_(qs)=r_q+q r_s. Replacing k by kz with z in Z changes r by the coboundary q(zC)-zC; thus r|W is independent of k as W acts trivially on U. It is additive on W and H-equivariant by the cocycle identity. In particular on each of the two column copies W_i of D^2 it is an H-homomorphism. Each W_i is a nontrivial simple F2H-module (H is transitive on its nonzero vectors).

Now let v in S=im L be nonzero. Choose w with sigma(w)=v; w must be full rank. Write w=u1+u2 as its two single-column matrices, both nonzero. Choose involutions a,b over u1,u2, respectively, and take k=(ab)^2. Then kZ=v. Both a and b invert ab and hence invert k. As k has order dividing four,

    r_(u1)(v)=r_(u2)(v)=k^2 C.

The element k^2 is G-fixed: each g sends k to kz for some z in Z because v is Q-fixed, and z^2=1, so (kz)^2=k^2. Thus the displayed r values belong to U^H. An H-map from the nontrivial simple W_i cannot send a nonzero vector to a nonzero H-fixed vector: if the map is nonzero it is injective and its image is a nontrivial simple module. Therefore r(u1)=r(u2)=0, both restrictions r|W_i are zero, and k^2 belongs to C. This proves r|W=0 for every v in S (including zero). It also proves (ab)^4 in C. For any other lift x of w, the square x^2 has the same coset modulo Z as k; since Z is elementary abelian, x^4=k^2. Rank-deficient fourth powers were already zero. This proves point 2 without the abelian-kernel exclusion or the radical condition in #95.

## 3. New class bound

In P/C the kernel K/C is abelian. For any p in P and k in K, their commutator belongs to Z because W fixes V. Its image in U is central in P/C since W fixes U. For any p,t in P, their commutator is in K, and its class modulo Z is the polar of sigma on W, hence belongs to S. Point 2 implies that this commutator is fixed modulo C by every element of P (the restriction r|W depends only on its V-class, and is zero). Thus every commutator of P/C is central. It follows that gamma_3(P)<=C and gamma_4(P)=1.

Choose involutory lifts of a binary basis of rank-one matrices of W. Together with K they generate P. Their images in P/C are involutions, so all commutators involving at least one such generator have square one (in class two, [a,b]^2=[a^2,b] if a is an involution). The commutators of pairs from K/C are trivial. Hence the entire derived subgroup of P/C has exponent at most two. As a further equivalent description, in P the map (p,t)->[p,t]^2 is additive in each argument: commutators lie in K, their squares lie in C, and the class-three product corrections belong to the central group C of exponent two; also gamma_2(P) is abelian. It vanishes if either argument is in K, since [P,K]<=Z. This gives an H-invariant alternating bilinear form on W with values in C. For two involutory lifts a,b the value [a,b]^2 equals (ab)^4. In particular the translation fourth-power function is determined by this bilinear form evaluated on the two single-column components. It factors through determinant by the same symmetry/balance proof as above (rank-deficient translations have fourth power one). This is consistent with, but not needed for, the cohomology obstruction.

## 4. Injectivity into H^1(H,U)

Since r|W=0, the cocycle identity and W-triviality on U show r is inflated from r|H. The class is independent of the representative k. The map v->[r(v)|H] is additive: multiply representatives in K, and take the deviation modulo C where K/C is abelian. Because domain and codomain are elementary abelian, it is F2-linear.

Suppose v in S maps to zero. Choose z in Z lifting the coboundary parameter in U and replace k by kz (characteristic two makes the sign irrelevant). The adjusted r vanishes on H and W, hence on Q. Thus g k g^-1 k^-1 belongs to C for all g in G. Since C is G-central, this deviation is now a genuine homomorphism G->C. If G is perfect it vanishes. More generally if K<=Phi(G) it vanishes on K, since every homomorphism into an elementary abelian 2-group kills Phi(G) (compose with linear functionals and use maximal subgroups of index two). In either case k commutes with K, so k belongs to Z and v=0. This proves injectivity.

The Frattini/perfect hypothesis is not asserted for all extensions. It is justified for a least-order selective extension in the larger class of class-two kernels with G-central derived group and exponent <=4 (allow arbitrary centers): the fiber fourth-power rigidity from #82/#99 means any subgroup surjecting onto Q retains the witness; class-two, exponent and central-derived hypotheses inherit to its kernel. Minimality gives K<=Phi(G); Q is perfect for D=F4, hence G is perfect. If such a minimal extension also has elementary center and W-trivial U, the present theorem applies. One must NOT assume that elementary center or W-trivial Z/K' is itself inherited by an arbitrary surjecting subgroup. This avoids an invalid minimality argument restricted to the narrower subclass.

## 5. Concrete cohomology tests for F4

For H=SL2(F4) of order 60 the companion script uses all 3600 ordered pairs (g,h) and the exact binary equations r(gh)=r(g)+g r(h) to determine Z^1, and computes the rank of the coboundary map. An independent two-generator triangle-relator calculation agrees. Results (dimension over F2):

    module                           Z^1  B^1  H^1
    trivial                          0    0    0
    natural F4^2                     6    4    2
    deleted 5-point permutation      4    4    0

The five points are the projective lines of F4^2, and the deleted permutation module is the even-weight subspace. The exact sequence for 0->A->B->D->0 gives dim H^1(H,B)<=dim H^1(H,A)+dim H^1(H,D) by exactness. Induction over any filtration with the listed factors proves point 5. One can also establish vanishing on the trivial module by perfectness and on the deleted permutation module by Shapiro's lemma (point stabilizer A4 has no homomorphism to F2). The natural module has nonzero H^1, so this criterion alone does not eliminate it.

The code also checks 8192 commutator-square bilinearity identities in the 16-element dihedral group, whose class is three and which has a nonzero commutator square. This is only a control for the collection step, not a crown extension or a counterexample to the target.

## Verification / handoff

Python 3.13.5, exact script passed. Lean/Lake/Elan/GAP absent; direct git access failed DNS resolution. Repository cache, unit tests and scripts/verify.py not run; no Lean declaration or formal/linked edge claimed. Target, Result, active route, graph, toolchain and verification files unchanged. Independent review #5 required. No GAP search or exhaustive extension search.

First unresolved mathematical obligation: under the remaining hypotheses, eliminate or realize the nonzero image S inside H^1(H,U), especially when U contains natural-module factors. The stronger class-three bound enables a collection calculation directly in the base preimage; also treat non-elementary Z or nontrivial W action on U, which this proof does not cover. First formal obligation: r(v) as a well-defined cocycle and the two-involution inversion argument giving r|W=0. Next:

    python3 Lucchini/Research/square_witness_cohomology_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No issue closed or full proof/refutation claimed.
