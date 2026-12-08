# Transvection norm obstruction for split algebra-group crown extensions

Issue #3, parent #1; graph node target (exploration, no selected route). Mathematical research. Base main d73e3f10c7168f411251eb80bc45a81a1581c8a4. Paper proof candidate, independent review and Lean verification pending. Builds on the [crown witness rank reduction](https://github.com/porarrirr/lucchini-20-49/blob/2863e27be33b91227049643447468d09e65976fe/research/strategies/abelian-crown-exponent-deficit.md), [mixed abelian 2-kernel obstruction](https://github.com/porarrirr/lucchini-20-49/blob/ada8dd529333ce357c7eb8d8a2ca15f5d90e6ad7/research/strategies/abelian-2-kernel-top-square.md), and its [tensor-algebra local model](https://github.com/porarrirr/lucchini-20-49/blob/ada8dd529333ce357c7eb8d8a2ca15f5d90e6ad7/research/failures/crown-base-rank-bounds-insufficient.md). Related PRs #8, #9. This is an obstruction to repairing that model within a broad class of algebras, not an assumption that all finite 2-groups are algebra groups.

## Theorem (candidate)

Let D be a finite field of characteristic 2, |D| >= 4, H=SL_2(D), V=D^2 and W=V direct sum V. Let J be a finite-dimensional nilpotent associative D-algebra with H acting by D-linear algebra automorphisms, and J/J^2 isomorphic to W as an H-module. Set P=1+J, K=1+J^2, and G=P semidirect H. Fix m=2^k, k>=2. Assume that every element (1+x,h) with x in J and h a nonidentity involution of H has order dividing m.

If J^(m+1)=0 and either k=2 or J^2 is commutative as an algebra, then exp(P) divides m.

Alternatively, the same conclusion holds without J^(m+1)=0 if J^2 is commutative, the quotient J -> W admits an H-equivariant D-linear section, and every lift in P of a rank-deficient pair in W has order dividing m.

Consequently no exponent-minimal G of either of these types can have exp_2(G)=2m. This excludes, for m=4, all H-equivariant truncated algebra models with J^5=0 and the prescribed degree-one quotient, even with a nonabelian kernel and no H-equivariant section. For general m the first case covers nonhomogeneous truncated associative algebras with commutative J^2. The second covers unbounded nilpotence degree with a section and commutative J^2.

## 1. Why the hypotheses on orders are necessary

Suppose G is exponent-minimal (every proper subgroup has smaller exponent), with quotient Q=W semidirect H as above. The map P -> W is 1+x -> x+J^2. Every odd-order element of Q is conjugate into H by Schur-Zassenhaus in the preimage of its cyclic image in H. Hence the preimage of any proper subgroup of Q containing a complement to W contains conjugates of all maximal odd-prime-power order witnesses of G. It cannot contain a maximal 2-power witness.

If w=(v1,v2) is rank deficient over D, some nonzero D-linear combination f of the coordinates is zero on w. The proper subgroup ker(f) semidirect H then contains (w,1). If h is a nonidentity involution, (h-1)V has dimension 1. Thus for any (w,h) some nonzero D-linear combination f(v1,v2) lies in (h-1)V. This element lies in the preimage under Q -> V semidirect H, induced by f, of a conjugate complement to V, because its vector component is a coboundary at h. That preimage is proper and contains a complement to W. Hence neither type of image can be the image of a maximal 2-power witness. In G, all elements over W and all those over involutions of H are 2-elements (P is a 2-group). Thus if exp_2(G)=2m, the order assumptions in the theorem follow. In fact exp_2(G)>=8: Q has 2-exponent 4, the one-coordinate subgroup has the same exponent as Q, and its preimage realizes all odd parts. If exp_2(G)=4, a 2-part of a lift of an order-4 element of that subgroup gives the full 2-part, contradiction. No larger 2-order is possible in H than 2: in characteristic 2 a 2-element of SL_2(D) is unipotent of degree at most 2. Therefore exp(P)|m, combined with the order bound on involution cosets, contradicts exp_2(G)=2m.

## 2. Extract two exact identities from the coset norm

Put n=m/2 and r=n/2 (both powers of 2, r=1 allowed). For any x in J, nonidentity involution h in H, and scalar lambda in D, the square of (1+lambda x,h) is 1+lambda c+lambda^2 d, where c=x+h(x), d=x h(x). Its m-th power is 1+(lambda c+lambda^2 d)^n. By assumption this is 1 for every lambda. Expand the square:
    (lambda c+lambda^2 d)^2 =
        lambda^2 c^2 + lambda^3 (cd+dc) + lambda^4 d^2.
For r>1 the three coefficients belong to commutative J^2, so raising to the r-th power is additive; for r=1 no commutativity is needed. We obtain
    lambda^n c^n + lambda^(3r) (cd+dc)^r + lambda^(2n) d^n = 0.
For nonzero lambda divide by lambda^n=lambda^(2r). The result is a degree <=2 polynomial in lambda^r, which takes at least three distinct nonzero values since Frobenius is bijective and |D|>=4. Vandermonde interpolation (valid for vector coefficients in J) gives in particular
    (x+h(x))^n = 0,       (x h(x))^n = 0.                  (1)
These identities are exact, not just homogeneous leading terms.

## 3. Determinant rigidity of the half-power

First work in the associated graded algebra A=gr J, with degree-one component W and induced H-action. In case of the alternative section hypothesis, instead work directly in A=J with the degree-one notation referring to the chosen H-invariant linear copy W in J. In both settings (1) gives, for any a in W and involution h,
    (a+h(a))^n=0,         (a h(a))^n=0.                  (2)
For gr J, take any x lifting a and pass to degrees n and 2n; for the section use x=a.

Every rank-deficient tuple in W is in the image of (1+h) on W for some nonidentity involution h: its two entries lie in a common D-line L, and in SL_2(D) a transvection with image of h-1 equal to L exists (choose a basis of V starting with a generator of L). The zero tuple is also covered. Thus the n-th power is zero on every rank-deficient tuple.

Define q(v,z)=(v,z)^n in A. Let a=(v,0) and b=(0,z). Then a^n=b^n=0 and
    q(v,z)=(ab+ba)^r.
For r>1 this follows by Frobenius additivity on the commuting products of degree >=2 (or J^2); for r=1 it is the direct square expansion. The right side is additive in v and z and is Frobenius-semilinear in each, with scalar rule lambda -> lambda^r. Indeed ab+ba is D-bilinear and its values lie in the commuting degree >=2 algebra when r>1. It vanishes on dependent pairs; in particular q(v,v)=0. Polarizing gives q(v,z)=q(z,v) in characteristic 2. Choose a D-basis e1,e2 of V; bilinear expansion with the scalar rule gives, for some C=q(e1,e2) in A,
    q(v,z)=det_D(v,z)^r C.
Therefore a^n=(h(a))^n for every a in W and every h in H (det h=1).

## 4. The product norm kills the top power

Fix an involution h, take any a in W and b=h(a). Let e=ab+ba. From (2), half-power equality, and the square expansion,
    0=(a+b)^n=a^n+b^n+e^r=e^r.
The algebra identity
    (ab)^2=a^2 b^2 + a e b
implies
    (ab)^n = (a^2 b^2)^r + (a e b)^r = a^n b^n.
For r=1 the second term is zero because e=0 and no commutativity assumption is used. For r>1 the terms commute since they belong to the degree >=2 algebra (or J^2); a^2 and b^2 commute as well. Finally (a e b)^r=a e^r (ba)^(r-1) b, using the commutativity of e and ba; hence it vanishes. (2) now yields
    0=(ab)^n=a^n b^n=a^(2n)=a^m.
In the graded case this says x^m belongs to J^(m+1) for every x in J, and the truncation implies x^m=0. Thus (1+x)^m=1 for all x, proving the first assertion.

## 5. Section case without truncation

Here K=1+J^2 is abelian. By the rank-deficient hypothesis (including the zero tuple) exp K divides m. Conjugation on K factors through W; denote it by alpha_w. If y lifts rank-deficient w and b in K, then y^m=(by)^m=1. Since y^2 belongs to K and K is abelian,
    (by)^m = (b alpha_w(b))^(m/2) y^m.
It follows that alpha_w acts trivially on K^(m/2) (the subgroup of (m/2)-th powers, of exponent at most 2), because inversion is the identity there. Rank-deficient vectors span W, so every alpha_w acts trivially on this subgroup. Consequently (by)^m=y^m for *every* w and every b in K. Each w has a lift of the form 1+a for a in the section; section 4 gives a^m=0 in J. All lifts therefore have m-th power 1. This proves the second assertion.

## 6. Verification, scope, and next obligation

The exact Python script Lucchini/Research/crown_norm_check.py checks the finite-field linear identities, not the group theorem: all 256 pairs in GF(4)^2 direct sum GF(4)^2, 60 SL2(4) elements, 15 involutions, their 3840 actions and all 76 rank-deficient pairs covered by transvection norms; also the 16 scalar interpolation matrices for k=2,...,17. Python 3.13.5, no dependencies, no GAP or group-library coverage. The general algebra argument above is a paper proof candidate and requires independent review.

The local tensor model in the cited failure note has J^5=0, so the theorem explains why modifying the degree-four functional alone cannot repair it: any associative D-linear quotient retaining the crown degree-one module and satisfying all nontrivial-involution coset bounds necessarily loses its maximal order-8 witness. This does not assume that every group is an algebra group. Embedding an arbitrary 2-group into units of its group algebra does not transfer the coset exponent identity to all units; applying scalar interpolation to such an embedding without that hypothesis would be invalid.

First unresolved mathematical goal: exclude non-algebra-group extensions, or remove the truncation/section assumptions and the commutativity restriction for higher exponents. In particular a nonsplit action of H on the preimage of W is not covered. Explore whether the coset power identities can be formulated for a group filtration whose associated graded is generated by the crown module, without extending them to unrelated units.

No Target/Result, graph, STATUS, toolchain or verifier edits. Lean/lake/elan/GAP absent; git ls-remote failed with DNS resolution failure. The repository could not be checked out locally, so repository tests, cache and scripts/verify.py were not run. AGENTS.md at current main explicitly allows a draft PR for unverified research. Next commands in a configured checkout: python3 Lucchini/Research/crown_norm_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The last command cannot itself check this prose argument. Independent mathematical review (#5) is required before integration.
