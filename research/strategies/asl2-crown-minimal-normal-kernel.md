# Excluding direct products of simple groups as kernels of the ASL(2,4) crown

Role: mathematical research, #3 (parent #1), exploration; graph node target. Base main: 5e19a3f589bed4d0ae6269dc0996408eebb905f8. Paper proof candidate, not Lean-formalized or independently reviewed.

## Statement

Let V = F_4^2, H = SL_2(F_4), W = V ⊕ V, and Q = W ⋊ H with diagonal action. Suppose π:G → Q is onto and G is finite. If K = ker π is a direct product of finite simple groups (abelian factors allowed, not necessarily isomorphic), then some proper subgroup of G has exponent exp(G). In particular K cannot be a minimal normal subgroup in an exponent-minimal G. No splitting or centrality assumption is made. The result depends on the classification of finite simple groups via the standard structure of their outer automorphism groups.

The crown Q is the three-generated CIG example in Detomi–Lucchini–Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, Proposition 3.1 (arXiv:1410.7569, https://arxiv.org/abs/1410.7569). This note extends the exclusion of central kernels in the branch research/central-extensions-asl2-crown (commit 92faaa213062f6c0f29f6364aa8348d35e4cf119) in a different direction. We give the rank obstruction directly rather than depending on a branch theorem.

## 1. Rank constraint on maximal-order 2-elements

Assume G is exponent-minimal, i.e. no proper subgroup has exponent exp(G). Write e_p(X) for the p-part of exp(X). For every prime p, there is a p-element of order e_p(G); choose these independently. Any subgroup containing one such element for every prime is all of G.

Every odd-order prime-power element in Q is conjugate into H: restricting to the preimage of its cyclic image in H gives a normal Hall 2-subgroup W, and Schur–Zassenhaus conjugates its cyclic complement into H. Independent conjugation lifts to G.

Let x be any 2-element of order e_2(G). Write π(x)=((v_1,v_2),h). If h ≠ 1, it is an involution and h-1 has rank 1 on V over F_4. Conjugation by W permits independently adding elements of (h-1)V to v_1 and v_2. Thus we can arrange both in the same one-dimensional complement of (h-1)V, where they are dependent. If h=1 and v_1,v_2 are dependent, no conjugation is needed. In either case there is a nonzero pair (λ,μ) in F_4^2 with λv_1+μv_2=0 after conjugation. The proper subgroup
    M = π^{-1}({(u_1,u_2): λu_1+μu_2=0} ⋊ H)
then contains a conjugate of x and conjugates of maximal odd prime-power witnesses, a contradiction.

Consequently EVERY maximal 2-element maps to a pair of F_4-linearly independent vectors of W, with trivial H-coordinate; in particular the image has order 2.

The 2-part of exp(Q) is 4, since 2-elements of H have order at most 2, W has exponent 2, and a nontrivial unipotent h together with a vector not fixed by h yields an element of order 4. If e_2(G)=4, such an order-4 element with nontrivial H-coordinate has a 2-element lift of order exactly 4 (take the odd part of the exponent of any lift as a power). This contradicts the constraint. Therefore e_2(G)=2n≥8. Because no maximal 2-element lies in K, e_2(K)<2n; since x²∈K has order n, e_2(K)=n≥4.

## 2. Linear algebra: rank-deficient matrices meet every coset of codimension at most 3

Identify W with 2×2 matrices over F_4 by taking v_1,v_2 as columns. Let f:W→E be an F_2-linear map with dim_F2 E≤3. Every value attained by f is attained on a matrix of F_4-rank at most 1.

Proof. Replace E by the image of f, so f is onto. For each of the five F_4-lines L≤V, let U_L=L⊕L≤W. These consist of rank-at-most-one matrices. For distinct lines L,M, U_L+U_M=W, so f(U_L)+f(U_M)=E.

Suppose z∈E is not in any f(U_L). In particular z≠0. Choose an F_2-linear functional ℓ_L on E that vanishes on f(U_L) and satisfies ℓ_L(z)=1, using extension of a vector-space basis. The five functionals are pairwise distinct: if ℓ_L=ℓ_M, it vanishes on f(U_L)+f(U_M)=E, contrary to its value on z. But there are only 2^(dim E−1)≤4 linear functionals taking value 1 on z. Contradiction.

This proof requires no computation. It applies equally to a homomorphism into a group when its image is elementary abelian of 2-rank at most 3.

## 3. Outer automorphisms

For any finite nonabelian simple group S, every elementary abelian 2-subgroup of Out(S) has rank at most 3. Here is the CFSG-dependent justification. Alternating groups have outer group of order at most 2 except A_6 (order 4), and sporadic simple groups have outer group of order at most 2. The Tits group has outer group of order 2. For groups of Lie type, use the diagonal subgroup D=Outdiag(S) and field/graph quotient; see Gorenstein–Lyons–Solomon, *The Classification of the Finite Simple Groups*, no. 3, Theorem 2.5.12, or B. Kunyavskiĭ, *The Bogomolov multiplier of finite simple groups*, §2.3(3), p. 213 (https://cims.nyu.edu/~tschinke/books/rationality/final-old/kunyavski/kunyavski.pdf#page=5). The latter explicitly describes the action in the even orthogonal case.

If D is cyclic, the intersection of an elementary abelian 2-subgroup E with D has rank at most 1, and its image in the field/graph quotient has rank at most 2 (the field part is cyclic and the graph part is trivial, C_2, or S_3; the exceptional graph-field cyclic cases also satisfy the bound). Thus rank E≤3.

The only noncyclic diagonal case is untwisted type D_{2m}(q), q odd, where D=C_2². The quotient is a product of a cyclic field group and a graph group C_2 or S_3; field automorphisms centralize D and graph automorphisms act faithfully on D. If the graph projection of E is trivial, the image rank is at most 1 and rank E≤2+1=3. Otherwise its graph image contains an involution acting nontrivially on D. Since E is abelian, E∩D lies in the fixed space of this involution, which has dimension 1 over F_2, giving rank E≤1+2=3. This covers the remaining case.

## 4. Nonabelian direct-product kernel

Because x² has order n≥4 and K is a direct product of simple groups, at least one nonabelian simple factor S_i has an x²-coordinate of order n. Its simple isomorphism type S therefore has e_2(S)=n. Let J denote the indices of all factors isomorphic to S. They are permuted by G, and K acts trivially on these indices by conjugation; hence the permutation action of π^{-1}(W) on J factors through W.

**Case A: W acts nontrivially on J.** The rank-at-most-one elements generate W (already the two coordinate summands suffice). Choose one such w_0 acting nontrivially on J. Its permutation is an involution and has a transposed pair i,j. Choose a 2-element lift y of w_0. Then y²∈K. For k∈S_i, let z=ky. In the product decomposition,
    z² = k (y k y^{-1}) y².
Its i-th coordinate is k_i (y²)_i since y sends S_i to S_j. Choose k_i so that this coordinate equals a fixed element of order n in S_i. The j-th coordinate has the same order n: z centralizes its own square and interchanges S_i,S_j by conjugation. All other coordinates of z² are unchanged from y² and are of 2-power order. Therefore z² is a 2-element of order n (all 2-powers in K are bounded by n). It follows that z has order 2n. But π(z)=w_0 has rank at most 1, contradicting §1.

**Case B: W acts trivially on J.** In particular π^{-1}(W) normalizes S_i. Conjugation on S_i modulo inner automorphisms gives a homomorphism f_i:W→Out(S_i), since K acts by inner automorphisms on S_i. The image is elementary abelian of 2-rank at most 3 by §3. Put w=π(x). By §2 there is w_0∈W of rank at most 1 with f_i(w_0)=f_i(w). Choose a 2-element lift y of w_0 (if w_0=0 take y=1).

Equality of the outer automorphisms means that for some k∈S_i the conjugation automorphism of z=ky on S_i is exactly that of x. Both z² and x² belong to K. Squaring the automorphisms shows that their i-th coordinates induce the same inner automorphism of S_i. Since S_i is centerless, the i-th coordinates agree and have order n. All other coordinates of z² equal those of y², because y normalizes S_i and k is supported on S_i. Thus z² has 2-power order n and z has order 2n. Again π(z)=w_0 has rank at most 1, contradiction.

If K has only abelian simple factors, then e_2(K)≤2, already contradicting n≥4. The above cases exhaust direct products of finite simple groups. This proves the claim. A minimal nontrivial normal subgroup of a finite group is characteristically simple, hence such a direct product. Therefore no exponent-minimal G with this crown quotient has minimal normal kernel. QED.

## 5. Scope and next obligation

This rules out even nonsplit, noncentral extensions of the specific crown Q whose kernel is a single minimal normal subgroup, and more generally any direct product of simple groups. It does not assert that an arbitrary kernel has this form, nor does it exclude all other generator-critical crowns. In particular it does not prove 20.49. A counterexample with this crown would have a kernel which is not a direct product of simple groups and, by §1, whose 2-exponent is exactly half of that of G. A least-order counterexample would have a normal series strictly between 1 and K. Next obligation: handle extensions with at least two chief layers in the kernel, especially nonsplit extensions of 2-groups; the rank-one replacement in §4 need not preserve an element's order through a second layer.

No graph, active route, Target or verifier changes. No GAP search was used. The linear algebra and group-theoretic proofs are mathematical text, not kernel-checked declarations. Local git failed with DNS error and lean/lake/elan are absent, so scripts/verify.py cannot run here. Under AGENTS.md no PR is opened before the required verification. Next command in a configured checkout: lake exe cache get && python3 scripts/verify.py. Independent review of the mathematical proof (including the CFSG input) is required before adopting it.
