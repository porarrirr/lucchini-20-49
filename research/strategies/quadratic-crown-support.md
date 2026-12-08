# Quadratic support of exponent witnesses in nonsplit abelian-crown extensions

Refs #3, #1 and PR #8 (same-characteristic nonsplit case). Mathematical research; paper proof, not Lean-verified. No selected route or graph dependency is changed.

## Statement

Let p be a prime, A a nonzero elementary abelian p-group with an H-module structure, Q=A^t ⋊ H with diagonal action, and beta:G→Q a surjection of finite groups. Assume its kernel N is an elementary abelian p-group central in P=beta^{-1}(A^t). This centrality holds, in particular, if N is a minimal normal subgroup of G: P is a normal p-group, its fixed points on N are nonzero by the orbit counting congruence modulo p, and the fixed space is G-invariant, so P fixes all N.

If t≥3, G has a proper subgroup of the same exponent. No splitting of beta is required. Thus such G cannot be a smallest counterexample to 20.49. This is a restriction on an elementary abelian kernel over the crown, not a claim that the kernel of the crown quotient of every smallest counterexample is elementary abelian.

## Proof

Write L=A⋊H. For a nonempty S⊆{1,...,t}, let B_S=A^S⋊H be the coordinate subcrown and G_S=beta^{-1}(B_S). Here coordinates outside S are zero. The diagonal action identifies Q with a subgroup of L^t and every B_S contains a copy of L, so exp(B_S)=exp(Q). For S proper, G_S is proper. For every prime l≠p the l-parts of exp(G), exp(Q), and exp(G_S) coincide: quotient maps preserve l-parts of exponent for p-group kernels (a Sylow l-subgroup maps injectively and the quotient has exponent dividing that of the original group).

Put m=p^{v_p(exp(Q))}. Every p-element g of G has g^m∈N, hence exp_p(G)≤pm. If exp_p(G)=m, every nonempty proper S already works. Otherwise choose a p-element g with g^m≠1; it has order pm. Write beta(g)=(a_1,...,a_t,h), where h is a p-element. Choose x lifting (0,...,0,h) and y_i in P lifting the vector supported on coordinate i with entry a_i. Because x and g lie over p-elements and N is a p-group, they are p-elements. The y_i belong to P and the product y_1...y_t x differs from g by an element of N; absorb that difference into y_1 to arrange equality.

P/N is abelian and N is central in P, so [P,P]≤N≤Z(P); P has class at most 2. Fix the commutator convention [u,v]=uvu^{-1}v^{-1}. For each S (including the empty set), let
    F(S) = ( (product_{i in S, increasing} y_i) x )^m.
Every F(S) belongs to N because the image of the element is a p-element in Q. Define y_{i,j}=x^j y_i x^{-j} for 0≤j<m and U_i=product_{j=0}^{m-1} y_{i,j} in increasing order. The power expansion in G is
    F(S) = (product_{j=0}^{m-1} product_{i in S} y_{i,j}) x^m.
All y_{i,j} are in P. Reorder the double product by coordinate, preserving the order inside each coordinate. The only inversions involve i<k and j<l with y_{k,j} preceding y_{i,l}. Each swap contributes a central commutator in N. Consequently
    F(S)=x^m product_{i in S} U_i product_{i<k in S} C_{ik},
    C_{ik}=product_{0≤j<l<m} [y_{k,j},y_{i,l}].
Indeed x^m=F(empty)∈N and U_i=F({i})x^{-m}∈N; all factors on the right now commute. Each C_{ik} is independent of S. In particular,
    C_{ik}=F({i,k}) F({i})^{-1} F({k})^{-1} F(empty).
If every F(S) for |S|≤2 were trivial, all constant, singleton and pair factors would be trivial, and F({1,...,t})=g^m would be trivial. Contradiction. Some S of size at most 2 has F(S)≠1. If S is empty, enlarge it to any singleton (the witness x remains in G_S; there is no need for F of that singleton to be nontrivial). Since t≥3, this gives a nonempty proper S and an element in G_S of order pm. Combining the prime parts proves exp(G_S)=exp(G). QED.

## Refinement 1: odd p and a low-order H component

Suppose p is odd, t≥2, exp_p(G)=pm and a maximal p-order witness projects to h∈H of order n<m. Set r=m/n, a positive power of p divisible by p. With the notation above, z_S=((product y_i)x)^n lies in P. In a class-2 group, (uv)^r=u^r v^r times a commutator raised to ±binom(r,2). The latter vanishes because [P,P] has exponent dividing p and p divides binom(r,2). Therefore z↦z^r is a homomorphism on P, vanishes on N, and factors through P/N.

Modulo N the element z_S equals the sum, over i∈S, of the n-term h-norm of a_i in coordinate i, because h^n=1. Hence F(S)=z_S^r is the product of the F({i}) for i∈S. Since F(all)≠1, one singleton has F({i})≠1. Its preimage is a proper exponent-preserving subgroup. Thus, in a minimal-exponent G satisfying these hypotheses with t≥2 and odd p, EVERY maximal p-order witness must project to an h of order exactly m, not a smaller p-power. This does not require h to act trivially on N.

## Refinement 2: t=2 forces an alternating balanced cross term

Now assume t=2, A is irreducible as F_p[H]-module, D=End_H(A) (a finite field by Schur's lemma and Wedderburn's little theorem), and G is minimal-exponent (no proper subgroup with equal exponent). Retain the kernel hypotheses and exp_p(G)=pm. For a fixed p-element h∈H and arbitrary a,b∈A, the same power expansion applies to lifts x,y_1(a),y_2(b). The preimages of either coordinate subcrown contain all the prime-to-p exponent parts, so their p-exponent is at most m; thus F(empty)=F({1})=F({2})=1 for all lift choices. The formula gives F({1,2})=C_{12}(a,b). The commutator pairing P/N × P/N → N is F_p-bilinear (central commutators and elementary abelian domain/range). Conjugation by x induces h on P/N. It follows directly that C_{12}:A×A→N is F_p-bilinear, independent of the chosen lifts of a,b.

For every lambda∈D, the graph {(a,lambda a): a∈A}⋊H is a proper subcrown isomorphic to L, hence exponent-preserving in Q. Its preimage must have p-exponent at most m. Therefore C_{12}(a,lambda a)=0 (additive notation in N). In particular C_{12} is alternating, and polarization gives C_{12}(a,lambda b)=C_{12}(lambda a,b) for all a,b. So C_{12} factors as an F_p-linear map from the underlying F_p-space of the exterior square wedge_D^2 A to N; no D-module structure on N is assumed. If dim_D A=1 this forces C_{12}=0 for every h, contradicting the existence of a maximal p-order witness. Thus t=2 additionally requires dim_D A≥2 and a nonzero alternating D-balanced power obstruction for some h. This is a necessary condition, not a construction of a minimal-exponent group.

## Refinement 3: a Jordan restriction if h fixes N

In the t=2 case, write B(a,b)=[y_2(a),y_1(b)] additively in N. If h acts trivially on N, equivariance of the commutator pairing under x gives
    C_{12}(a,b)=sum_{d=1}^{m-1} (m-d) B(b,h^d a).
For m≥2, the polynomial sum_{d=1}^{m-1}(m-d)T^d over F_p equals T(T-1)^{m-2}: differentiate sum_{d=0}^{m-1} T^d=(T-1)^{m-1} and multiply by -T. Thus C_{12}(a,b)=B(b,h(h-1)^{m-2}a). A nonzero witness requires (h-1)^{m-2}≠0 on A. On the other hand, the m-term norm (h-1)^{m-1} vanishes on A since every (a,h) is a p-element in L of order dividing m, and h^m=1. Therefore h must have a Jordan block of size exactly m-1 on A. In this paragraph the first argument of C denotes the coordinate-1 entry a; B's arguments are coordinate-2 then coordinate-1. The h-fixes-N assumption is essential for the displayed simplification.

In fact at least TWO such blocks are required over D. Let T=h(h-1)^{m-2}, a D-linear operator. The radical of the alternating D-balanced C contains ker(T) in the first argument and hence in both arguments. If rank_D(T)≤1, C descends to an alternating D-balanced pairing on a D-space of dimension at most one, which must be zero. Therefore rank_D(T)≥2. As (h-1)^{m-1}=0, rank_D(T) counts exactly the Jordan blocks of size m-1. In particular dim_D(A)≥2(m-1). For dim_D(A)=2 and m>2 this excludes every witness whose H component fixes N (and hence excludes such extensions with central kernel, if m>2). The bound makes no claim for h acting nontrivially on N or for m=2.

## Boundary and next obligation

For t=2, class-2 collection alone cannot force a singleton witness. Example D8=<r,s | r^4=s^2=1,srs=r^{-1}>, N=<r^2>, Q=C2^2 with coordinate basis sN, rsN. Both reflection lifts and their N-cosets have order 2, but s(rs) has order 4. This is NOT a counterexample to 20.49 or the stronger proper-subgroup assertion (the cyclic subgroup <r> has full exponent); it shows exactly why the singleton conclusion cannot follow solely from collection in characteristic 2.

First remaining obligation in this extension class: exclude t=2 with dim_D A≥2 and a nonzero alternating balanced cross term (or construct an exponent-minimal example). For odd p a witness must have h of maximal p-order in Q; if h fixes N, its action must have at least two Jordan blocks of size m-1 over D. For general crown quotients the kernel may not satisfy the hypotheses, so further reduction is required. No claim of full proof or formal verification.

Related evidence: [PR #8](https://github.com/porarrirr/lucchini-20-49/pull/8) excludes split same-characteristic irreducible extensions and arbitrary cross-characteristic p-group kernels. This note treats nonsplit same-characteristic elementary abelian kernels under the stated centrality condition. The proof uses only elementary finite-group arguments and the explicit crown semidirect product.

## Reproducible illustration and verification status

Run `python3 Lucchini/Research/crown_support_check.py`. Python 3.13.5, fixed seed 2049, 600 sampled coordinate triples (200 for each H component) in the explicit group of order 3^14 with Q=(F_3^4)^3 ⋊ C3, where the action has two size-2 Jordan blocks. All subset and commutator identities passed; 231 triples had nonzero full powers. This is a scoped illustration of the collection identity, not an exhaustive group-library search, not a test of irreducibility (A here is reducible), and not a proof of the universal statement. The paper argument above is independent of the experiment.

Lean/Lake unavailable in the local execution environment, and git ls-remote failed with GitHub DNS resolution error. Project verifier not run, no PR opened under AGENTS.md; next command after checkout is `python3 scripts/verify.py`. The graph is unchanged and all new results remain at paper-proof level pending independent review.
