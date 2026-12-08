# Low-order rank-one square lifts exclude class-two base preimages

Refs #3, #1, #18, #37, #63, #73, #85, #101, #102; graph node target, exploration. Primary role: mathematical research. Paper proof candidate, independent review required. No selected route or formal dependency is claimed. The novelty relative to #73 is that the *entire* class-two preimage branch is impossible, without the abelian-kernel certificate, and class-three preimages have rigid highest powers and admit odd-kernel descent.

## 1. Setup and rank-one roots

Let D be a finite field of characteristic two, H=SL2(D), W=M2(D) additive with left action, Q=W semidirect H. Let pi:G->Q be a finite surjection, K its kernel, N=pi^-1(W). A BAD quotient element is any 2-element other than a full-rank translation; assume every 2-element over BAD has order dividing m=2^b, and some x over a full-rank translation has order 2m. Assume b>=2; b=1 is already impossible by the square-root argument below. Every 2-element of G has order dividing 2m if that is the maximal 2-order; the arguments in class <=3 below also establish this bound on P from the BAD condition alone. Choose P in Syl_2(N) containing x, S=P intersect K. Then P maps onto W and S has exponent dividing m. P/S=W, so gamma_2(P)<=S.

For each nonzero rank-one matrix w, choose a nonidentity transvection h in H with fixed line im(w). The image of 1+h on D^2 is exactly that line, so choose v in W with (1+h)v=w. In Q, (v,h)^2=(w,1), and (v,h) is a BAD element of order four. Let R=pi^-1(W semidirect <h>). Choose T in Syl_2(R) containing P; T maps onto W semidirect <h>, and T intersect N=P. A lift t in T of (v,h) satisfies t^m=1. Hence u=t^2 belongs to P, maps to w and has order dividing m/2. This holds for every rank-one w and for the chosen P, even when P is not normal in G. If m=2 it contradicts w!=0.

Let U be a collection of these low-order representatives, one for every rank-one w. Then P=<S,U>, because rank-one translations generate W. The extra square-root information is stronger than saying that all rank-one lifts have order dividing m. It is the information absent from the local class-two examples in #73.

## 2. Class two: unconditional exclusion

Suppose class(P)<=2. The commutator subgroup C=gamma_2(P) is central. Every commutator of two elements of S has order dividing m/2: collection at m in the subgroup S gives (kl)^m=k^m l^m [l,k]^binom(m,2)=1, and the binomial coefficient is m/2 times an odd number. Every commutator involving u in U has order dividing m/2 since [u,p]^(m/2)=[u^(m/2),p]=1. As S and U generate P, exp C divides m/2. Class-two collection now gives (ab)^m=a^m b^m for all a,b in P. All generators S union U have m-th power 1; hence exp P divides m, contradicting x. No assumption on the odd part of K, the exponent of [S,S], the action of H, or the existing abelian-kernel calculation is needed.

Consequently, in every selective extension, x^m lies in gamma_3(P): apply the same proof to P/gamma_3(P), with the induced map onto W and the same images of S and U. All the hypotheses of the internal class-two argument hold in this quotient. Thus class(P)>=3. This concerns the base preimage P, not the full Sylow subgroup of G in #23/#101.

## 3. Class three: power rigidity and exact commutator exponents

Assume class(P)<=3. Put C=gamma_2(P), L=gamma_3(P). Then C is abelian, C<=S, and L is central. In particular exp C divides m. For c in C and k in S, the subgroup <c,k> has class at most two and exponent dividing m (it is contained in S). Collection gives [c,k]^(m/2)=1. For u in U, [c,u] is central, so [c,u]^(m/2)=[c,u^(m/2)]=1. Since S union U generates P and L is central, exp L divides m/2.

Use [a,b]=a^-1 b^-1 a b. In any class-three group, writing c=[y,x], d=[c,x], e=[c,y], collection gives
    (xy)^n=x^n y^n c^binom(n,2) d^binom(n,3) e^(binom(n,2)+2binom(n,3)).
Indeed moving the next x past the existing powers of y and c contributes respectively the next c exponent and the d,e increments; then moving the final y past c contributes another central e factor. More explicitly, the three exponent recurrences at n->n+1 are A'=A+n, B'=B+A, E'=E+binom(n,2)+A+n; their solutions from n=1 are the displayed binomial coefficients. At n=m, both triple coefficients are divisible by m/2. Hence
    (ab)^m=a^m b^m [b,a]^(m/2).                 (1)
Here the odd factor m-1 in binom(m,2) is immaterial since exp C divides m. Also [a^m,b]=[a,b]^m [[a,b],a]^binom(m,2)=1. Thus all m-th powers are central. Commutator collection in C, with triple terms killed on taking m/2-th powers, shows B(a,b)=[b,a]^(m/2) is an alternating bicharacter with values in Omega_1(Z(P)); centrality follows from exp L | m/2. From (1), m-th powers of generators vanish and every product has m-th power an involution or identity, so the asserted bound exp P | 2m follows even without a separate assumption.

For k in S and u in U, k,u,ku all have BAD images, so (1) gives B(k,u)=1. Likewise for k,l in S. Therefore B kills S in both variables. Equation (1) then yields (ak)^m=a^m for every a in P,k in S. The function F:W->Omega_1(Z(P)), F(pi(a))=a^m, is well-defined and quadratic over F2, with polarization the descended B; it vanishes on every rank-one translation and at zero.

The determinant factorization is elementary: write W as two columns (v,w). F(v,0)=F(0,w)=0, hence F(v,w)=beta(v,w) for a binary bilinear map beta. Rank deficiency gives beta(v,lambda v)=0 for all lambda in D. Polarizing this relation yields beta(v,lambda w)=beta(w,lambda v); taking lambda=1 gives symmetry, and hence D-balancing. Expanding in a D-basis e1,e2 of D^2, the same-axis terms vanish and the remaining two terms combine into F(v,w)=lambda0(det(v,w)), for an F2-linear map lambda0:D->Omega_1(Z(P)). It is nonzero by x.

For u in U, v in P, collection of [u^(m/2),v]=1 gives
    [u,v]^(m/2) = [[u,v],u]^(-binom(m/2,2)).
The right side belongs to L^(m/4) (and is an involution). Since S and U generate P and B kills S, all B values belong to L^(m/4). Since U generates W and F vanishes on rank-one generators, (1) gives F(W) <= L^(m/4). Nonzero F implies B is nonzero, and therefore exp C=m and exp L=m/2. In particular any surviving class-three base preimage must simultaneously saturate these two bounds, at every exponent parameter. This strengthens the conclusion x^m in gamma_3(P) to x^m in gamma_3(P)^(m/4) <= [S,P]^(m/4). It excludes all class-three base preimages with exp gamma_2(P)<m or exp gamma_3(P)<m/2.

## 4. Odd-kernel descent for class-three base preimages

Suppose the original selective extension has a class <=3 P. First replace G by N_G(P). The Frattini argument gives G=N N_G(P), and pi(P)=W=pi(N); hence the normalizer surjects onto Q, contains x, and preserves every BAD bound. Now P is a normal Sylow 2-subgroup of N, S is a normal Sylow 2-subgroup of K, and all maximal witnesses belong to P.

Take a Hall odd complement A0 of S in K. Schur-Zassenhaus gives existence and S-conjugacy of the complements (S is soluble). Normality of K gives G=S N_G(A0). Write x=s y with y in N_G(A0) intersect P (since s in P). The fiber rigidity in section 3 gives y^m=x^m!=1, and y has order 2m. The normalizer of A0 surjects onto Q and its intersection with K is C_S(A0) A0, by normality of S and trivial intersection with A0. Quotient this normalizer by its normal odd subgroup A0 to obtain G0->Q, with 2-group kernel C_S(A0), retaining the witness, class <=3 base preimage, and all BAD bounds. Indeed each 2-element downstairs lifts to a 2-element of exactly the same order by choosing a Sylow 2-subgroup over its cyclic subgroup. The preimage of W has Sylow 2-subgroup the image of P intersect N_G(A0), hence its class is <=3. If A0 is nontrivial, order strictly decreases.

Thus existence of a selective extension with base preimage of class <=3 implies existence with 2-kernel in that subclass. In any least-order such extension at fixed Q,m the kernel is a 2-group, regardless of whether the top-power map on S is a homomorphism or whether W centralizes the top commutators. This is a different sufficient condition from #63/#85. Also, after the normalizer reduction F is G-equivariant, and det is Q-conjugation invariant on W, so F(W) is central in G. In a least-order selective extension in this subclass the image F(W) has order two: if two independent nonzero values exist, quotient by the central subgroup generated by one retains the other and all hypotheses, contradicting minimality. Every nontrivial G-normal subgroup contained in K must contain that unique nontrivial top power, by the same quotient argument. Any subgroup mapping onto Q contains a 2-element above each good translation (use its Sylow 2-subgroup over W), so rigidity also gives K<=Phi(G) in the least-order case.

## 5. Exact controls and limitations

Run node Lucchini/Research/rank_one_square_lift_check.js. Executed the exact same JS regression function in the V8 runtime, then uploaded its function source with a Node entrypoint. Counts:
- SL2(4): 60 elements, 15 nonidentity involutions; the union of (1+h)W covers exactly 76 deficient matrices including zero (all 75 rank-one); 15,360 determinant-invariance checks.
- D8 x C4 (32 elements), D16 x C4 (64), Heisenberg over Z/4 (64) and Z/8 (512): respectively 1,024, 4,096, 4,096, 262,144 exact ordered pair checks of (1), the commutator bounds and fiber rigidity.
- D16 x C4 gives a class-three local example with two designated coordinate axes having short involution lifts, a good order-eight witness, commutator maximum 4 and triple commutator maximum 2. This shows the internal two-generator lemma alone cannot exclude class three; it does NOT have the stipulated SL2(D) quotient or its full rank-one set.
- Both Heisenberg examples have class two and a top-power witness but fail the short-root hypothesis (a rank-one axis has no lift of order <=m/2); this independently explains why local rank-deficient order bounds alone do not give the new exclusion.

These are exact auxiliary checks only, not a group-library enumeration or proof of the original conjecture. No global class-three example is constructed. Lean/Lake/Elan/GAP unavailable (command -v returned no paths); git ls-remote failed with Could not resolve host: github.com. Repository cache, unit tests and verify.py NOT RUN. No formal declaration, proof graph, selected route, Target, Result, STATUS or verifier changes. Independent mathematical review #5 required.

First remaining mathematical obligation: exclude or construct class-three preimages over the full crown under the additional constraint F(W) <= gamma_3(P)^(m/4), exp gamma_2(P)=m, exp gamma_3(P)=m/2. At m=4 the witness lies in the central elementary abelian triple-commutator module. Combine with the full BAD outside-translation relations, not just the two-axis model. The arbitrary class >=4 case and other crown types remain open. Formalize the class-two power argument first, then the class-three collection formula, followed by odd-kernel descent. Next commands:
    node Lucchini/Research/rank_one_square_lift_check.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
Do not close #1 or #3; the target is not solved.
