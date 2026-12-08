# Agent 01: exact nonmembership in the full class-two augmented closure

Refs #1, #3, #5, #18, #54, #93, #96; target, exploration. Role: mathematical/refutation research. **Exact decision for the marked order-eight class-two exponent-four branch: the good fourth power survives the complete forbidden-relator closure.** This is an independent replay of the input separator from #93, using a different algorithm that does not require the parity frame or its rank calculation. It is not a new independently searched separator. It does not compute the full rank of #96's augmented echelon matrix, which is unnecessary for the requested target membership decision. No Lean theorem is claimed.

## Fixed marking and exact claim

Let Q = M2(F4) : SL2(4), acting by left multiplication, with F4 represented by F2[t]/(t²+t+1). Let F be the free group on x,a,b mapping respectively to the identity translation matrix, the matrix (0,1;1,1), and the matrix (0,1;1,2). This is #96's marking (512,768,65) after cyclically permuting generators and relabelling the same Cayley graph; #93 orders x first. Let R = ker(F -> Q). A bad element means a 2-element other than a full-rank translation, including the identity. Define D4 as the normal closure in F of t^4 for every t with bad image, together with the relations making R class at most two and exponent dividing four. The claim is x^4 not in D4. Equivalently the marked good fourth power is not in the full augmented forbidden span of #96.

The finite witness quotient constructed below has order 15*2^249, kernel of order 2^239, and exponent 120; no two-generated subgroup has exponent 120. This last statement is a paper-level argument with exact computational hypotheses, not a Lean-verified negation of Target.

## 1. Scalar certificate, parity and full signatures

The input is the scalar separator at immutable #93 head
afc05a679facc943f224a23921c60b7a416f6ddb,
research/certificates/crown-exp120-v1/sample.dual.gz
(Git blob daaf7fceb5378a8168fbed66d2a520e2860b31c7).
The independent checker builds the actual right Cayley graph of Q, a rooted spanning tree, and its 30,721 non-tree oriented edges, giving a Schreier free basis r_i of R. It interprets the input as a homomorphism f:R -> H_c, where H_c is the group on U x F2 (U=F2^173) with product
(v,z)(w,t)=(v+w,z+t+c(v,w)).
Here c is a bilinear lower-triangular collector. Associativity follows from bilinearity; squares and commutators are central of exponent dividing two, so the group is finite, class at most two, and exponent dividing four. The input gives one image for each free Schreier generator, so this is an actual homomorphism, not a linearized relation test. The checker verifies P:R -> U (the parity of f) is onto by choosing a Schreier generator s_j above each coordinate vector. On every original basis generator it verifies P(g r_i g^-1)=M_g P(r_i) for each of x,a,b, with M_g invertible. Thus ker(P) is F-invariant. It evaluates x^4 directly as (0,1).

For h in Q choose a lift t_h and write f_h(r)=f(t_h r t_h^-1). The following finite binary representation is useful independently of the input. Let A=F2^n, n=30721, and also denote by P:A -> U the induced parity projection. Let Gamma(U) be the free square/commutator space on d=173 coordinates (dimension d(d+1)/2). The universal compressed kernel B is A x Gamma(U) with collector c0(Pa,Pb), where c0 has the diagonal coordinates and the lower-triangular cross terms. Every f_h factors through B: its parity factors through P, and the central square/commutator map factors through Gamma(U). This follows from the usual free class-two exponent-four collection identity. For clarity, in any class-two exponent-four group the commutators have order dividing two, since [u,v]^4=1 and (uv)^4=u^4 v^4 [v,u]^6; hence squares are central and the universal collector is valid. The universal free collector on A is factored by the central kernel of Gamma(A)->Gamma(U). This kernel is F-invariant because P is equivariant. Therefore F acts on B and its central elementary abelian subgroup C=ker(B->U)=ker(P) x Gamma(U). The quotient map R->B is onto: the original generators span A, and squares and commutators of the retained s_j span Gamma(U).

The restriction of f_h to C is a scalar linear functional lambda_h. Its normalized signature consists of:

* ell_h, the square and commutator values of f_h(s_j);
* delta_h(i), the scalar difference between f_h(r_i) and the ordered product of f_h(s_j) over the support of P(r_i).

The two elements in this difference have identical parity. The difference is their XOR of scalar coordinates because their quotient is central. With the canonical ordered section built from s_j, collection gives
lambda_h(a,z)=delta_h dot a + ell_h(z) for (a,z) in C.
All delta_h entries for the chosen s_j vanish. Conversely a signature whose restriction to C is zero has ell_h=0 and delta_h in the row space of P; vanishing on the selected unit coordinates then forces delta_h=0. Thus the full signature encodes precisely the linear functional, injectively, including the nuisance parity offsets. It is not enough to use ell_h alone.

Changing t_h by an element of R does not change the restriction: P=0 on C, so f_h(C) is central. Conjugation by a marked generator therefore gives an invertible linear action on the functional space. Starting at h=1, the checker computes full signatures and only expands linearly independent ones by h -> hg for all three marked generators. A dependent full signature adds no new orbit directions, including under subsequent conjugation. Since the action is invertible and the space finite dimensional, positive-generator closure is full F-closure. This is exact, without enumerating all of Q.

The actual run found **rank 66 of the full signatures and rank 66 of their quadratic projections**, after 141 distinct translated evaluations. This second equality is essential and replaces the rank-30548 frame proof: for the selected orbit basis of 66 functionals, the joint map Lambda:C -> F2^66 already maps Gamma(U) onto F2^66. Hence the image of C in the combined scalar quotient is generated by squares and commutators of the retained s_j. No extra central directions can come from discarded original parity generators.

Put N=intersection over all h in Q of ker(f_h), a normal subgroup of F contained in R. The checked orbit basis computes N exactly: joint parity vanishes iff P=0, and all lambda_h are spanned by those selected. For K=R/N, parity maps onto U with kernel of order 2^66 generated by squares and commutators of the retained words. Consequently the retained 173 generators generate K: their parity images generate U, and their squares and commutators generate its entire central parity kernel. In particular |K|=2^(173+66). This argument requires neither the 30,548-word frame nor a claim about its independence.

## 2. Complete forbidden-fiber test

For each representative q of a nonidentity bad conjugacy class choose a lift t. In G=F/N put alpha(r)=t r t^-1 on K. Then
(rt)^4 = N_t(r) t^4,   N_t(r)=r alpha(r) alpha²(r) alpha³(r).
Collection in the class-two kernel gives
N_t(rs)=N_t(r)N_t(s) product_{0<=i<j<4}[alpha^i(s),alpha^j(r)],
up to the harmless inversion of commutators of order two. The mixed defect is bilinear in the two Frattini parity arguments. Since the retained words generate K, it suffices to check the constant t^4, all 173 single norms, and all 173² ordered mixed defects. If the mixed defects vanish, the norm is a homomorphism, hence checking the generators proves that it is identically one. The identity fiber is automatic from exp(K)|4. All conjugates follow from F-normality.

Each check is made in all 66 orbit-basis scalar maps. In the implementation a translated inner loop at h*q^i does not on its own evaluate the conjugated word: the prefix t^i contributes the scalar commutator with the inner loop. The checker includes it and cross-checks against literal signed words. The mixed test uses the symmetric polarization of c and exactly evaluates every entry of a binary matrix product (or direct dot products). A zero packed row is an exact statement about all entries, not a sample.

The independent enumeration gives 315 bad involutions and 3600 bad order-four elements, 6+15 conjugacy classes. The exact tests passed:

- 92,163 generator parity action checks and the good target maps to (0,1).
- 141 full conjugations; full and quadratic ranks both 66.
- 1,386 constants, 239,778 single norms, and 41,481,594 ordered mixed constraints.
- The four blocks [0,4), [4,8), [8,15), [15,21) all passed. The first eight were then replayed with the faster packed mixed algorithm and also passed.
- 480 order-three/order-five pairs generate H, 3600 crossed-homomorphism identities, noninner and natural-module checks pass.
- Path-potential controls compare literal signed word evaluation with cached tree potentials. The first single norm of each representative/orbit map cross-checks all four prefix conjugations.

Thus all bad lifts have fourth power one in G, while x^4 survives in f=f_1. In particular the full normal closure D4 cannot contain x^4. Since K has class at most two and exponent dividing four, its parity map kills every genuine forbidden fourth-power parity. It therefore factors through #96's binary quotient. By the universal collector construction K is also a quotient of #96's compressed B after imposing all forbidden relations; a vanishing target in that full augmented closure would contradict this finite quotient. No rank of the full central relation space is asserted.

## 3. Consequence for Lucchini 20.49

The order of Q is 15360=15*2^10, and |G|=15*2^249. Any 2-element in G over the identity or a bad element of Q has order dividing four. Every lift of a good involution has eighth power one, since its square is in K; x has order eight. The odd parts of element orders divide 15 by Lagrange, and both 3 and 5 occur by Cauchy, so exp(G)=120.

Let L be the image in Q of any subgroup of exponent 120 in G. L contains a good translation (take the 2-part of an element whose order has 2-part eight). Its image in H=SL2(4) contains elements of orders 3 and 5, since the kernels of the projections are 2-groups. The exact finite check of all such pairs shows that this image equals H.

The additive natural module V=F4² is irreducible over F2: H is transitive on the fifteen nonzero vectors. Every H-equivariant F2-endomorphism is multiplication by an F4 scalar: the stabilizer of e1 fixes exactly F4 e1, and transitivity determines the value on every nonzero vector. In V+V, any proper H-submodule is either contained in one copy or a graph of an H-equivariant scalar endomorphism. Indeed project onto the first copy; if onto, the kernel is either the entire second copy (giving the entire sum) or zero. In either proper case all translation matrices are singular. Since L∩M2(F4) is H-invariant and contains an invertible matrix, it is all M2(F4). Hence L=Q.

But Q is not two-generated. For H, the crossed-homomorphism space with values in V has F4-dimension at least three: the coboundaries have dimension two (there are no H-fixed vectors), and
d([[a,b],[c,d]])=((ab)^2,(cd)^2)
is a noninner crossed homomorphism. Its cocycle law follows directly by multiplying matrices and using determinant 1 and u^4=u in F4; the finite checker also verifies all 3600 identities and excludes all 16 coboundaries. For any generating pair h1,h2 of H, evaluation of crossed homomorphisms into V×V is injective (values on generators determine the cocycle), so its image has codimension at most one. For a putative pair generating Q, take the two coordinate pairs of translation components in V×V. They are linearly dependent modulo that evaluation image. A nonzero F4-linear combination of the two V copies maps both putative generators into the proper graph of a crossed homomorphism in V:H. The map Q->V:H is surjective, a contradiction. Thus Q has no generating pair. Every subgroup of exponent 120 in G must surject onto Q, so none can be two-generated.

The exact mathematical conclusion is a finite counterexample candidate with the full forbidden-relator criterion independently verified. The remaining repository obligation is formalizing the construction and checked certificate, not collecting more necessary-condition survivors.

## 4. Reproduction and limits

From a checkout of this PR, with the #93 commit accessible:

    work=$(mktemp -d)
    git show afc05a679facc943f224a23921c60b7a416f6ddb:research/certificates/crown-exp120-v1/sample.dual.gz > "$work/sample.dual.gz"
    node Lucchini/Research/check_crown_augmented_dual.js "$work/sample.dual.gz"

Expected: SIGNATURE ORBIT COMPLETE: 66 full and quadratic rank; 141 checked conjugations; ALL FIBERS PASS: 1386 constants, 239778 singles, 41481594 mixed checks. The Node command combines the independently executed stages. No packages other than Node standard fs/zlib are needed. In the actual execution, the GitHub connector supplied the pinned gzip bytes and the V8 JavaScript environment used crown_augmented_gzip.js to decode them (including the CRC32 and exact size check); the checker was run directly in that environment. Preflight ~6 seconds, full signature orbit ~39 seconds total, packed fiber blocks ~24–30 seconds including preflight. Timings are approximate. Peak memory not measured.

Immutable executed implementations: 221ae7b0778749cbeffba55098203fa153ad6ef5 (full signature closure); e273a78811b985eb7f82bea40b4a583a0d52060f (direct first eight fibers); c252aea16441a81c54dfe5893ad2f57ecfc7edf3 (packed remaining thirteen); b00123176d495a8e89cd91a0d540c523e37e5659 (packed first eight and independent crown checks). The final source removes the unused unfinished frame path and makes the complete signature path the default. The initial independent implementation omitted prefix conjugation and failed a single-norm check, then was corrected and all blocks passed. A separate attempt to check the frame rank exceeded the execution time limit; no rank claim is inferred from that attempt.

Lean, Lake and Elan were unavailable; git ls-remote failed due to DNS; repository Python tests and scripts/verify.py not run. No Lean proof declaration, Target, Result, graph, STATUS, verifier, lockfile or selected-route change. Draft PR required by AGENTS.md. First unresolved goal for Lean is an exact finite certificate checker plus the normal-core/group interface and independent #5 review. No issue should be closed solely on this replay.
