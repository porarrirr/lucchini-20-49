# Frattini-central fourth powers on the matrix crown

Mathematical research, exploration; refs #3, #1, #18, #51, #54, #56.
Graph node: target (off-route candidate). This argument is independent of the
abelian relation-lattice computations. It applies over every finite field of
characteristic two, including the odd field degrees left by #56.

## Proposition

Let D be a finite field of characteristic two, W=M_2(D) under addition,
and let N -> W be a finite extension with kernel K of nilpotency class at
most two and exponent dividing four. Suppose:

1. W acts trivially on K/Phi(K) by conjugation;
2. W acts trivially on Omega_1(Z(K)) = {z in Z(K): z^2=1};
3. every lift in N of every rank-one matrix in W has fourth power one.

Then every element of N has fourth power one.

Both actions are well-defined: inner automorphisms of K act trivially on
the two named groups. No splitting, odd-order group, global crown action,
or bound on the rank of K is required.

## Proof candidate (ordinary group theory, not Lean checked)

Put P=Phi(K)=K^2[K,K] and Z=Z(K). All commutators in K have order
dividing two: in class two, [a^4,b]=[a,b]^4=1 and
(ab)^4=a^4 b^4 [b,a]^6=1. Hence all squares centralize K and P is
central elementary abelian.

By assumption 1, every conjugation alpha by an element of N on K has
alpha(k)=k d_alpha(k) with d_alpha(k) in P. Such alpha fixes every
square and commutator of K, hence P pointwise. These automorphisms have
order dividing two and commute (their composition adds the deviations).
Consequently for all a,b in N, a^2 and c=[a,b] lie in Z: they are
in K because W is elementary abelian, and conjugation by them on K is
trivial. Also [N,Z] is contained in P, which is central in N.

For a,b in N, collecting (ab)^2 gives the product of a^2, b^2,
[a,b]^{-1} and a central factor in P. These factors commute because
they all belong to Z. Squaring and using exponent two of P gives

    (ab)^4 = a^4 b^4 [a,b]^2.                 (1)

For k in K, [k,a] lies in P and k^4=1. Thus (ka)^4=a^4. Define
f:W -> Z^2 by f(w)=a^4 for any lift a. Here Z^2 is elementary abelian
and central in N since Z^2 <= P. Use additive notation in Z^2 from now on.
Equation (1) says its polar B(w,v)=f(w+v)+f(w)+f(v) is [a,b]^2.
This is biadditive: the commutator identities for a product introduce
only conjugations of elements in Z, whose deviations lie in P, and
squaring kills these deviations; all resulting factors in Z commute.
This also shows the polar is independent of the choice of lifts.

Write a matrix as its two columns (u,v). The restrictions of f to either
column separately vanish, so f(u,v)=B((u,0),(0,v)), biadditive over F2.
Write this last pairing as g(u,v). For any scalar lambda in D,
g(u,lambda u)=0 by assumption 3 (also for u=0). Polarizing in u
gives g(u,lambda v)=g(v,lambda u); lambda=1 gives symmetry, and
therefore g(u,lambda v)=g(lambda u,v). Taking a D-basis e1,e2 of D^2,
the diagonal terms vanish and the cross terms show that, for the additive
map L(d)=g(e1,d e2),

    f(w)=L(det w).                           (2)

This argument is only F2-linear on the target; it does not assume that
Z^2 is a D-vector space.

Now use assumption 2. Conjugation by a lift a of w on Z is
alpha_a(z)=z d_w(z), where d_w:Z -> P is a homomorphism, since Z is
abelian. This does not depend on the lift (K centralizes Z).
It vanishes on Omega_1(Z), so it uniquely factors through the surjective
square map Z -> Z^2, giving an F2-linear map

    D_w:Z^2 -> P,    D_w(z^2)=d_w(z).

These maps are additive in w: composition of conjugations adds their
deviations since N fixes P.

Let w be any nonzero rank-one matrix, let v be arbitrary, and choose
lifts a,b respectively. Then a^4=1, and a^2 is in Omega_1(Z), hence
[a^2,b]=1 by assumption 2. For c=[a,b] in Z the commutator identity
[a^2,b]=a c a^-1 c gives 1=c^2 d_w(c). Therefore

    D_w(B(w,v)) = B(w,v),                     (3)

using the inclusion Z^2 <= P. For a nonzero rank-one w, the polar
of determinant v -> det(w+v)+det(w)+det(v) is a nonzero D-linear
functional on M_2(D) and is surjective onto D (some entry of w is
nonzero). By (2) its image after L is exactly I=im L. Thus (3)
forces D_w to restrict to the identity on I for EVERY nonzero rank-one w.

Choose w1,w2 distinct nonzero matrices supported in the first column
such that w1+w2 is nonzero (e.g. e1,e2 in that column). All three are
rank one. Additivity gives D_(w1+w2)|_I = id_I + id_I = 0, whereas
(3) says it is id_I. Hence I=0. Equation (2) implies f=0, proving
the proposition.

## Consequences and exact limits

For the fixed Q=W semidirect SL2(4) in #18, take N to be the inverse
image of W. In the selective order-eight situation rank-one lifts
are forbidden and at least one full-rank lift has order eight. The
proposition rules this out under the two additional action conditions
for ANY class-two exponent-four kernel, not merely the two central
covers already tested.

* If W acts trivially on K/Phi(K), every fourth power over W is in
  Z(K)^2 even without assumption 2. In particular an elementary
  abelian center already excludes a witness. Together with the
  conditional abelian-kernel exclusion of #36/#48, a surviving witness
  must belong to Z(K)^2 intersect [K,K].
* If Omega_1(Z(K)) is contained in Phi(K), assumption 2 follows from 1.
  This includes a nonabelian kernel with cyclic center: its unique
  central involution is in the nontrivial commutator subgroup.
* Even without assumption 2, equation (2) holds. If there is an action
  of G on N inducing the usual left SL2(D) action on W, f(W) is fixed
  pointwise by all of G when G/N=SL2(D), because determinant is
  invariant. If G is additionally monolithic and f(W) is nonzero,
  then f(W) is the unique minimal normal subgroup and has order two:
  every nonzero one-dimensional subspace of the central elementary
  abelian group f(W) is normal. This is conditional on monolithicity.
* A remaining selective extension must have a nontrivial W-action on
  K/Phi(K), or a nontrivial W-action on Omega_1(Z(K)) even though
  W fixes K/Phi(K). In the second branch the deviation gives a
  nonzero map W -> Hom(Omega_1(Z(K))/(Omega_1(Z(K)) intersect
  Phi(K)), Phi(K)). It follows that Omega_1(Z(K)) is not contained
  in Phi(K). Neither branch is excluded here.

Do not conflate assumption 1 with assumption 2. On K=D8 x C2,
the automorphism fixing D8 and sending the independent central
involution c to c*r^2 (r is the order-four rotation) acts trivially
on K/Phi(K) but nontrivially on Omega_1(Z(K)). This is an explicit
counterexample to the implication, not to the proposition or 20.49.

The full rank-one geometry is also essential to this argument. In D16
with kernel <r^2> of order four and quotient C2^2, both reflection
cosets have fourth power one but the rotation coset has a lift of
order eight. Both action assumptions hold. This does not satisfy
the matrix rank-one hypothesis.

## Verification and handoff

Python 3.13.5 controls in Lucchini/Research/frattini_central_power_check.py:
all 75 nonzero rank-one matrices in M_2(F4), each with all 256 possible
polar arguments; 256 D16 ordered pairs for the fourth-power formula,
and 256 D8 x C2 ordered pairs for the automorphism. These are exact
small controls, not a GAP group-library enumeration or a full extension
search.

Lean/Lake/Elan/GAP were not present; git ls-remote failed DNS resolution.
Repository cache, unit tests and verifier not run. This is a paper
proof candidate, not a formal declaration. No route or graph status
change, no target/result change. Independent mathematical review needed.

First remaining obligation: in the selective class-two exponent-four
kernel branch, either eliminate the nontrivial W-action on K/Phi(K),
or handle the action on central involutions when the Frattini action
is trivial. The latter may be approached via the H-equivariant
deviation map above and the square/commutator identities before
assuming the center action is trivial. For a formalizer, first prove
(1) under the central elementary deviation hypotheses, then formalize
the determinant factor and the additive-map contradiction.

Next commands:
    python3 Lucchini/Research/frattini_central_power_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No claim to prove or refute Kourovka 20.49 in full.
