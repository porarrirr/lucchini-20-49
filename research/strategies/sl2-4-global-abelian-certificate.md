# Global Z/4 certificate excludes all abelian 2-kernels over the SL2(4) crown

Refs #3, #1, #18 (graph node target; exploration, no selected route). Role: mathematical research. Computer-assisted mathematical argument; independent certificate checker executed, but not Lean-verified or independently reviewed. This discharges the explicit lattice-membership obligation in [PR #18](https://github.com/porarrirr/lucchini-20-49/pull/18), conditional on the mathematical reduction there; it is not a resolution of 20.49.

## Exact assertion and mathematical consequence

Use the notation of [the universal-extension note at 9a3c4cf](https://github.com/porarrirr/lucchini-20-49/blob/9a3c4cfac10afe020b9f1ec27d2cf278052b6c63/research/strategies/sl2-4-universal-extension.md). Put Q=(F4^2)^2 semidirect SL2(F4), with |Q|=15360, and F=Z*C3*C5 on generators x,y,z. Map these respectively to w0=(e1,e2), h3=(0,1;1,1), h5=(0,1;1,alpha) in Q, where alpha^2=alpha+1. Let R be the kernel and A=R/[R,R]. A 2-element of Q is good if its H-component is 1 and its two vector coordinates are independent over F4. B is the set of all other 2-elements, including 1. Define D_3 in A to be the span of [f^4] for rho(f) in B. Then

    [x^4] belongs to D_3.

The certificate establishes this modulo 4A, which suffices since 4A is contained in D_3 (take f in R).

For completeness, for any a>=3 let m=2^(a-1) and D_a be the span of [f^m] for rho(f) in B. Since f^4 is in R for every such f, D_a=2^(a-3)D_3 and [x^m]=2^(a-3)[x^4]. Thus [x^m] is in D_a for all a>=3, without any bound on kernel rank, order or exponent.

If G is exponent-minimal and maps onto Q with abelian 2-group kernel K, all maximal-order 2-elements must project to good elements: for a forbidden q=(v1,v2,h), choose a nonzero F4-linear row f such that f(v1,v2) is in (h-1)V. This exists for h=1 by rank deficiency and for h of order two because dim(V/(h-1)V)=1. In the row quotient V semidirect H, q lies in a conjugate of the complement H. Its preimage in G is a proper subgroup containing this maximal 2-witness and some conjugate of every odd prime-power witness, by coprime conjugacy in V semidirect H. This contradicts exponent-minimality. The 2-exponent is 2^a with a>=3, since Q has forbidden elements of order four. Pick maximal 2-witness x and witnesses y,z of orders 3,5. These generate G by exponent-minimality, since exp(G)=2^a*15. Normalize the image of x by a multiplicity-coordinate GL2(F4) automorphism of Q; conjugate and take appropriate powers of y,z independently so their images are h3,h5 (Sylow conjugacy, coprime conjugacy). They still generate G. The induced F->G map sends R to K and, as K is abelian, factors on R through A. All forbidden lifts have mth power 1, so D_a maps to 0. But [x^m] is in D_a and x has order 2m, a contradiction. This rules out all exponent-minimal extensions of the stated type. It does not rule out arbitrary Q or arbitrary nonabelian kernels.

## Certificate construction and independent check

For the finite-index cover of the presentation complex of F, vertices are Q, positive directed edges (q,s) for s=x,y,z go from q to qs, and there is a 2-cell for each y^3 or z^5 loop. Its first integral homology is A by the covering-space identification of pi_1 and abelianization. The y- and z-cycles are edge-disjoint within each label. Deleting one edge per such cycle and replacing it by the negative sum of the other edges eliminates the 2-cell relations integrally. A spanning tree then yields 22529 free cycle coordinates, consistent with 1+15360*(2-1/3-1/5). These operations also work over Z/4. Alternatively, since H_0 is free, reduction of A modulo 4 equals first homology with Z/4 coefficients.

For each q in B choose the BFS word t_q in the generator order x,y,z. Denote its fourth-power cycle by P_q. For a vertex a and a generator s put b=as and let L_(a,s) be the closed walk t_a s t_b^{-1}. A second valid row is

    N_(q,a,s) = sum_{j=0}^3 q^j L_(a,s)

where the action on chains is left translation. Indeed, by collection in A, [(t_q r)^4]-[t_q^4]=(1+q+q^2+q^3)[r] (possibly inverse order, same sum since q^4=1). Thus each of these rows belongs to D_3. No norm row for a good q is used.

The C++ generator adds all 3915 nonidentity forbidden P_q, then adds norm rows selected by a dual-character test. All row operations are over Z/4; an odd pivot is a unit and its double is also kept in the even-row span. The search retains provenance as coefficients on the original rows and returns a certificate with 17862 nonzero terms (coefficient 1,2,3 and either P_q or N_(q,a,s)). It need not span the entire D_3 to establish the inclusion. The selection strategy, rank computation and random shuffle are NOT trusted by the checker.

The independent Python checker uses a different GF(4) multiplication implementation and the original 46080 directed edges, with no Gaussian elimination or tree-coordinate projection. It verifies that each certificate term uses a forbidden q and is exactly a closed power or norm chain. It subtracts x^4 and adds the indicated linear combination. It then verifies that every x-edge coefficient is zero mod 4 and that residual y- and z-edge coefficients are constant around each respective 2-cell boundary. These are precisely sufficient conditions for the difference to be a sum of the presentation 2-cell boundaries modulo 4. This is an explicit, reproducible certificate of the inclusion, not a numerical estimate or a sampled group search.

## Executed verification

From the repository root, using GNU g++ 14.2.0 and Python 3.13.5:

    g++ -O3 -march=native Lucchini/Research/crown_global_certificate.cpp -o /tmp/crown_certificate
    /tmp/crown_certificate 3000 40
    python3 Lucchini/Research/check_crown_certificate.py crown_certificate.txt

Output:

    initial odd/even 3600 3906 rows 3915
    iter 0 checked 24 added 3000 odd 6342 even 6904 rows 6915
    iter 1 checked 24 added 3000 odd 8957 even 9901 rows 9915
    iter 2 checked 24 added 3000 odd 11440 even 12767 rows 12915
    iter 3 checked 24 added 3000 odd 14439 even 15766 rows 15915
    iter 4 checked 24 added 3000 odd 17307 even 18762 rows 18915
    iter 5 checked 24 added 3000 odd 20304 even 21759 rows 21915
    iter 6 checked 24 added 3000 odd 22413 even 22522 rows 24915
    certificate nonzero terms 17862
    MEMBER rows=24915 odd=22413 even=22522 iter=7
    PASS: 17862 terms; all 46080 directed edge coefficients verified modulo 4

Generator 98.48 s, peak RSS 528128 KiB; independent checker 1.66 s, peak RSS 104736 KiB. The generated certificate SHA256 (this libstdc++ shuffle implementation) was 41b7b02c081a579c45ac173b1ecc5b0f3638bb6e15455a0b309ccfbc7990b015. Source SHA256:
- C++ 6cf73072961e9fc1ea69e985de8d09176126b0ae5f2dae4828cef02f3dceb4fc
- Python 5d776e81b5fd310935f76b377a9cdc3f7ab9b6ab5218ad235912ab797f834868

Different standard-library shuffle implementations may produce different valid certificates; use the independent checker. The fixed seed and row cap are search parameters, not mathematical assumptions. Do not accept a run that fails to produce a certificate and PASS. No GAP library search. Lean/Lake/Elan absent and git ls-remote failed "Could not resolve host: github.com"; repository tests, cache fetch and verifier **not run**. Source blob hashes on the submitted branch match the executed local files. No claim of kernel-checked Lean proof. No modifications to Target, Result, proof graph, STATUS, verifier or selected route.

## Remaining exact obligation

For an exponent-minimal G over the same Q with arbitrary 2-group kernel K, every maximal good witness x satisfies x^m in [K,K]: apply the same relation identity after quotienting K by its derived subgroup (all forbidden powers are still trivial). The obstruction is now specifically to rule out nontrivial top powers lying in the derived subgroup. For a=3, the observed odd-pivot rank 22413 gives the candidate bound dim_F2 K/Phi(K)<=22529-22413=116 for the universal kernel, because abelianization modulo squares kills the odd rows. This numerical rank bound is not independently certified by the chain certificate and should be separately checked before use. A next exact computation is the class-two exponent-four quotient of the universal extension from PR #18, using its restricted abelianization before passing to the commutator layer. If x^4 survives there, that gives a genuine counterexample; if not, it excludes that additional class of kernels. The global elementary abelian extension of a central enlargement of Q in PR #17 is not settled if the combined kernel over Q is nonabelian.

Next commands: regenerate and independently check the certificate above; then lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. Review the covering-space identification and the reduction from exponent-minimal groups independently in #5; formalize the certificate soundness bridge in Lean. Keep this off-route candidate until independent mathematical and formal verification.
