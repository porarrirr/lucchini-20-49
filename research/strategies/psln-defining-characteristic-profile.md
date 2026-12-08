# Defining-characteristic outer profiles in PSL_n and split Lie type

Mathematical research for #3 and #1, graph node target, exploration. Extends the conditional descent criterion in draft [#22](https://github.com/porarrirr/lucchini-20-49/pull/22) at e13c2de5474e24588082a286aba9433acf320c51. Base main 90ec05d5ebe369ee41f57848588019c944469237. No selected route or formal dependency claimed.

## 1. Exact profile for all PSL_n in defining characteristic

Let S=PSL_n(q), q=p^f, n>=3 (so S is simple). Set e=min{p^a:p^a>=n}. For a p-element d in Out(S), let c_p(d) denote the largest order of a p-element of Aut(S) in the outer coset d. Then

    c_p(d) = e |d|.                                           (1)

This includes graph and graph-field cosets in characteristic 2. It does not assert a formula in cross-characteristic.

Use the standard automorphism description Out(S)=D semidirect (F x C2), where D=PGL_n(q)/PSL_n(q) is cyclic of order gcd(n,q-1), F is cyclic of order f (field Frobenius), and the graph involution is inverse transpose. Reference: [Abelian supplements in almost simple groups](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/abelian-supplements-in-almost-simple-groups/DC431FD5F2999BC34548AE2AB6634AA1), linear case; [automorphism description, q odd](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/characterization-of-the-groups-pslnq-and-psunq-by-their-2fusion-systems-q-odd/F46C1CFEA764E82B15306829BF7B9060).

D has order prime to p. Write b for the projection of d to F x C2. Since d is a p-element, its order equals |b|, and <d> and <b> are complements to D in D semidirect <b>. By conjugacy of complements (Schur-Zassenhaus) d is D-conjugate to b. The profile is invariant under outer conjugation (lift the conjugator to Aut(S)), so it suffices to consider b=sigma tau^epsilon with sigma a field p-automorphism, epsilon=0 or 1, epsilon=1 possible only for p=2. Write m=|sigma| and r=|b|=lcm(m,2^epsilon).

The maximum p-order in S is e: p-elements in SL_n(q) are unipotent, their orders are bounded by e using (I+N)^(p^a)=I+N^(p^a), and a full Jordan block attains e. The central quotient preserves p-element orders and every p-element in the quotient has a p-element lift. Thus every p-element in the coset b has order <=re (its r-th power is in S). We construct equality.

### Field-only cosets, all p

Let J0 be the nilpotent matrix with ones on the first superdiagonal and choose a in F_q with nonzero trace T=sum_{i=0}^{m-1} sigma^i(a) to the fixed field. Such a exists because finite-field trace is surjective; equivalently its polynomial has distinct monomials of degree less than q and is nonzero. Set A=I+a J0 in SL_n(q). Then

    (A sigma)^m = A sigma(A) ... sigma^(m-1)(A).

Here A denotes its inner automorphism when taking the product in Aut(S). The matrix product is upper unitriangular with T on every first-superdiagonal entry. Its nilpotent part has (n-1)-st power with top-right entry T^(n-1) nonzero, so its order is e. The coset representative therefore has order me. The formula includes m=1.

### Graph-field cosets in characteristic 2, m>=2

Let J be the antidiagonal permutation matrix, determinant 1 in characteristic 2, and use the graph representative gamma(A)=J A^(-T) J. It differs from tau by an inner automorphism, has order two, commutes with sigma and stabilizes the upper unitriangular group U. On the homomorphism lambda:U->F_q^(n-1) given by first-superdiagonal entries, gamma reverses coordinates (the minus sign from inversion disappears in characteristic 2). Consequently lambda of the m-th power of A sigma gamma is the additive norm of lambda(A) under sigma times reversal.

Choose a with T=Tr_sigma(a) nonzero as above. On each two-element orbit of the reversal, set one coordinate of lambda(A) to a and the other to zero. At a fixed coordinate set it to a. Any such coordinate vector is realized by a unitriangular A. On a two-element orbit the norm coordinates are B=sum_{i=0}^{m/2-1} sigma^(2i)(a) and sigma(B), both nonzero since T=B+sigma(B) is nonzero. At a fixed coordinate the norm is T. Thus all first-superdiagonal entries of the matrix norm are nonzero; its nilpotent part has index n and its order is e. The automorphism A sigma gamma has order me=re, as required.

### Pure graph in characteristic 2

For odd n the reversal of n-1 coordinates has no fixed coordinate. Choose one entry equal to 1 and the other zero in each pair. The square of A gamma has first-superdiagonal entries all 1, so has order e. The graph lift has order 2e.

For even n>=4, apply the odd case in dimension n-1. The pure inverse-transpose automorphism tau on SL_n(q) restricts to pure inverse-transpose on the upper-left SL_(n-1)(q) block. The odd-case graph lift can be written A' tau in that smaller group (absorb the smaller antidiagonal matrix in A'). Use diag(A',1) tau in dimension n. Its square is block diagonal and has the same p-order as in dimension n-1. The least power of two >=n-1 equals the least power of two >=n for every even n>=4 (n-1 is odd and >1). Hence its order is 2e. This argument does not falsely require a regular n-dimensional unipotent in the pure graph square at even n.

This proves (1).

## 2. Consequence for the crown obstruction

Fix Q=V^t semidirect H, with t>=2 and V a faithful nonzero irreducible F_p H-module. Consider the local obstruction property (L) of #22: E_p(pi^-1(B))<E_p(G) for every proper B<Q of p-power index. Minimize |G| without fixing E_p(G). The monolithic reduction and descent of #22 show that if its monolith is S^k, the profile (1) suffices with R=1 to rule out S.

For clarity, the key descent uses the embedding of a monolithic G with nonabelian monolith S^k into Aut(S) wr Sym(k); the kernel N of its outer-labelled permutation representation contains S^k. For any subgroup L containing S^k, the maximum p-order equals e times the maximum p-order of its image in that representation. The upper bound follows cycle by cycle from (1); for equality adjust the return automorphism on a maximal cycle by an inner automorphism in one factor, then take the p-part. If pi(N) is nontrivial it meets V^t nontrivially (the centralizer of V^t in Q is V^t). A coordinate projection from V^t to V is surjective on that intersection by irreducibility. Adjust a representative of maximal outer-labelled p-order by an element of N to land in the inverse image of ker(coordinate) semidirect H, contradicting (L). If pi(N)=1, the strictly smaller outer-labelled quotient still surjects onto Q and inherits (L) by cancellation of e. This contradicts minimality.

Thus **PSL_n(p^f) in defining characteristic, for every n>=3 and f>=1, cannot be a nonabelian monolith type of a smallest p-local obstruction** (conditional on the monolithic reduction of #22, which remains a paper proof). Together with #22 this includes all n>=2 in defining characteristic. This does not exclude larger local obstructions with this monolith, nor assert that the original conjecture is solved.

## 3. A more general field-coset criterion

The same trace mechanism works for untwisted split finite groups of Lie type, with the following explicit hypotheses to avoid small exceptions and exceptional graph-field automorphisms. Let S be the simple central quotient of the split simply connected group of F_q-points, with its rational maximal unipotent group U; assume its outer automorphism group has the ordinary decomposition D semidirect (F x Gamma), where D has order prime to the defining characteristic p, F is the field group and Gamma consists of pinned Dynkin diagram automorphisms. Require p not to divide |Gamma| for the conclusion about *all* p-cosets. This includes the ordinary untwisted cases in p>=5.

For a field p-automorphism sigma of order m, the simple-root coordinate homomorphism U -> direct sum of additive F_q (quotient by the positive non-simple root groups) is surjective and Frobenius acts componentwise. Select an element whose simple-root coordinates all have nonzero field trace. Its norm under sigma has every simple-root coordinate nonzero and is regular unipotent. Regular unipotents have maximal p-order among all unipotents: the regular conjugacy class is dense in the unipotent variety, and the closed equation x^k=1, for k the order of a regular unipotent, then holds on the whole variety. A regular unipotent exists in U(F_q) by the simple-root criterion. Passing to the central quotient does not change p-orders (the finite rational center has order prime to p). Thus if e=E_p(S), c_p(sigma)=me, with the same elementary upper bound as above. Conjugacy of complements to D reduces every outer p-element to a field element under the stated hypothesis. Formula (1), with e=E_p(S), then holds and the #22 descent applies.

References: [regular unipotent simple-root criterion](https://link.springer.com/article/10.1007/s40879-026-00895-4); [maximal p-order of regular unipotents](https://doi.org/10.1016/j.jalgebra.2019.04.025); [regular unipotent class](https://doi.org/10.1112/S0024610797004808). This is a conditional generalization with ordinary outer structure and simple central quotient as hypotheses, not an exhaustive audit of small or twisted groups.

In fact if a pinned diagram p-automorphism gamma has order dividing m=|sigma|, the mixed coset sigma gamma also has a regular norm: on a root orbit of length l dividing m, choose one coordinate a with nonzero full trace and the rest zero. Each output is a conjugate of the trace for sigma^l, which cannot vanish because its further trace is the nonzero full trace. This proves the profile for these mixed cosets individually. Pure graph and exceptional graph-field cases outside PSL_n, and cross-characteristic profiles, remain to be checked; no blanket exclusion is claimed.

## 4. Reproducibility, checks and handoff

Python 3.13.5: run python3 Lucchini/Research/psln_profile_check.py. Exact finite-field arithmetic verifies 89 explicit matrix witnesses and enumerates 52,481 elements of selected upper-unitriangular field/graph cosets (n=3..7, fields of orders 2,4,16,3,27,5; enumeration only where the unitriangular group order is <=4096). This is not a GAP library search. The enumerated subgroup, together with the relevant field/graph p-group, lies in a Sylow p-subgroup of the corresponding almost simple group; the exact upper bound is proved separately. The pure-graph even-n block argument is mathematical; small even-n cases are also tested by enumeration. The broader Lie-type argument has not been computationally checked. No counterexample to 20.49 found or claimed.

Lean/Lake/Elan/GAP unavailable; git ls-remote fails DNS (Could not resolve host: github.com). Repository cache, tests and verify.py not run. No formal declarations or proof graph links claimed. Draft per current AGENTS.md for independent mathematical review #5. No changes to Target, Result, verifier, graph or active route.

First remaining mathematical obligation for this branch: compute pure graph p-coset profiles in other diagram types, notably D4 triality and D_n/E6 in characteristic 2; also twisted and cross-characteristic groups. Even full resolution of the nonabelian monolith case still leaves abelian monoliths and the crown reduction. From configured checkout run python3 Lucchini/Research/psln_profile_check.py && lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. The repository verifier alone cannot establish this prose proof.
