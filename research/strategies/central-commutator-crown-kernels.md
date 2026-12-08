# Central-commutator mixed norms exclude extraspecial crown kernels

Refs #3, #1, #18, #51, #54, #56. Primary role: mathematical research; exploration, graph node target. Paper proof candidate, no Lean declaration or selected-route change.

## Claim

Let D be a finite field of characteristic two, W=M_2(D) additively, H=SL_2(D) acting by left multiplication, Q=W semidirect H. GOOD means (w,1) with det(w) nonzero; BAD means all other 2-elements. Let pi:G -> Q have a finite 2-group kernel K of class at most two and exponent dividing four. Suppose every lift of every BAD element has fourth power one. If C=[K,K] is central in G, then:

1. W acts trivially on V=K/Z(K).
2. The square of any lift of w in W, modulo Z(K), is a well-defined quadratic map s:W -> V, with s(w)=L(det w), where L:D -> V^H is F2-linear.
3. If Z(K) has exponent dividing two and either W acts trivially on Z(K) or V^H=0, every GOOD lift has order dividing four. In particular, this excludes ALL extraspecial 2-group kernels and ALL special 2-group kernels with central commutator in G, for every field degree. For such kernels any GOOD lift has order at most eight to begin with, so a selective maximum greater than four must be eight. This conclusion does not rely on the abelian-kernel lattice computation.

## Proof of 1

In a class-two group of exponent dividing four, C has exponent dividing two: (uv)^4=u^4 v^4 [v,u]^6, and [u^4,v]=[u,v]^4, so [u,v]^2=1. All squares are central. Thus V and C are elementary abelian; the commutator b:V x V -> C is alternating bilinear, with zero radical by definition of Z(K). Both are Q-modules because inner action by K is trivial. We use the extra hypothesis that C is a trivial Q-module.

Take any BAD q of order four, and t over q. Write alpha(k)=t k t^-1, A the induced action on V. Since every lift has fourth power one, t^4=1 and F(k)=k alpha(k) alpha^2(k) alpha^3(k)=1 for every k. The mixed identity of #54, obtained by collecting the k factors to the left in F(kl), gives

    1 = product_{0<=i<j<4} [alpha^i(l),alpha^j(k)].

Since alpha fixes C, in additive notation this becomes

    0 = sum_{d=1}^3 (4-d) b(v,A^d u)
      = b(v,(A+A^3)u)

for every u,v. Zero radical implies A+A^3=0, hence A^2=1. Thus every square of a BAD element of order four acts trivially on V.

For any nonzero rank-one w in W, let L0=im(w) and choose a nonidentity unipotent h in H with im(1+h)=ker(1+h)=L0. There exists u in W such that (1+h)u=w, columnwise. Then q=(u,h) has square (w,1) and order four. It is BAD. All rank-one matrices generate the additive group W (elementary matrices already suffice), hence W acts trivially on V. No Sylow or global transfer calculation is needed.

## Proof of 2

Let P=pi^-1(W). In P/Z(K) the kernel V is central elementary abelian by 1; the quotient W is elementary abelian too. Squaring lifts defines an F2-quadratic map s:W -> V, independent of lift, with alternating bilinear polarization. Indeed, multiplication by v in the central kernel does not affect squares, and the standard class-two square identity gives the polarization. For rank-one w, take q,t as above: t^2 is a lift of w and has square 1, so s(w)=0. Also s(0)=0.

Identify W with two columns a,b in D^2. The quadratic map vanishes on both coordinate axes, so s(a,b)=B(a,b) for an F2-bilinear map B. For every c in D, B(a,ca)=0. Polarization in a gives B(a,cb)=B(b,ca). At c=1 it yields symmetry; then B(a,cb)=B(ca,b). Expanding in the two standard D-basis vectors e1,e2 and using B(e_i,c e_i)=0 yields B(a,b)=L(det(a,b)), where L(c)=B(e1,c e2) is F2-linear. The square map is Q-equivariant, and H preserves determinants, so the image of L lies in V^H.

## Proof of 3

Let x lift any w in W. If V^H=0, part 2 gives x^2 in Z(K), so x^4=1 when the center has exponent dividing two.

Alternatively if W centralizes Z(K), then alpha_x acts trivially on V by 1 and fixes Z(K). Hence for each k in K, alpha_x(k)=k z_k with z_k in Z(K), and alpha_x^2(k)=k z_k^2=k. As alpha_x^2 is conjugation by x^2 in K, this implies x^2 in Z(K), so x^4=1. Extraspecial K has Z(K)=C of order two, necessarily central in G; more generally special K with central commutator has elementary abelian Z(K)=C central in G. These are therefore excluded.

## Scope and failure of a shortcut

The center-action hypothesis cannot simply be discarded in the last automorphism argument. A concrete group of order 32 has K=D8 x C2 of index two, with involutory generators a,b, central commutator c=[a,b], and extra central involution z. Define alpha by a->az, b->bz, c->c, z->zc. It is an automorphism, alpha^2=Inn(ab), alpha(ab)=ab. Adjoin t with t^2=ab and conjugation alpha; the multiplication on K x {0,1} is associative. Then t has order eight, C is central, Z(K) has exponent two, and t acts trivially on K/Z(K), but not on Z(K). This is NOT a selective crown extension, only a counterexample to the stronger abstract inference from trivial action on V and elementary center to fourth power one.

The preliminary alternate group-algebra diagonal-functional search was stopped after a 10-second timeout (21 of 1800 cyclic order-four subgroups, rank 7576/7612; target still nonzero in the partial quotient). No conclusion is drawn from that incomplete search; the mixed identity gives the stronger analytic exclusion for the stated class.

## Verification and handoff

The companion Python script exhaustively checks automorphisms of order dividing four for both extraspecial groups of order eight and both extraspecial groups of order 32 (8,16,496,656 such automorphisms, respectively; 144 and 240 with outer action of order four in the order-32 cases). For every one whose norm products all vanish, the induced action squares to one. It also checks all rank-deficient matrices are squares in the indicated semidirect products over GF(2), GF(4), GF(8) (10,76,568 matrices including zero), and associativity of the explicit order-32 scoped counterexample (32768 triples). Python 3.13.5, exact arithmetic, no GAP group-library coverage. The script is a regression check, not a general proof nor an extension enumeration.

Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS. Cache, repository tests and verifier not run. Independent mathematical review required (#5). Target, Result, active_route, graph and verifier unchanged.

First unresolved obligation: kernels for which [K,K] is a nontrivial Q-module, or those with a larger moving center and nonzero determinant image L in V^H. In the latter case the square map now factors through the small fixed subspace, so a nonzero fourth power with elementary center requires a nonzero square of an element of V^H. A concrete next task is to combine this restriction with the single-generator norm relations of #54 and the abelian quotient certificate #51.

Next commands:
    python3 Lucchini/Research/central_commutator_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Formalize first the mixed collection identity for m=4 with trivial commutator action, then the zero-radical argument. No claim of solving 20.49.
