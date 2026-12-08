# Reduction of all abelian 2-kernels over the SL2(4) crown to the trace double cover

Refs #3, #1, #18, #25, #28. Primary role: mathematical research; graph node target, exploration. Paper proof candidate; dependent on the independently reviewable computational exclusion in draft PR #28 (head 9f0ed23bffab9e38a81b366c344ac691fa9a9831). No change to the selected route.

## Exact mathematical delta

Let k=F4, V=k², W=V⊕V, H=SL2(k), Q=W⋊H. A good element of Q is (u,v,1) with det(u,v)≠0; bad means any other 2-element, including 1. Suppose G surjects to Q with finite abelian 2-group kernel K, and for some a≥3 a good lift x has order 2^a while every lift of every bad element has order dividing 2^(a−1). Then there exists a finite extension of the trace-center cover E in #28 by an elementary abelian 2-group, with a lift of a good order-four element of E of order eight, and every lift of every bad order-four element of E of order dividing four. Consequently the exclusion claimed by #28, once independently verified, excludes ALL these abelian-kernel candidates, with no bound on the exponent or number of factors of K. This is not a claim about nonabelian kernels, other crowns or the target itself.

### 1. Exponent compression

Use additive notation on K. Put n=2^(a−3), and quotient G by K[n]={k:nk=0}. This is characteristic in K because K is abelian. Every bad lift t has t^4 in K and (t^4)^n=1, so its fourth power vanishes in the quotient. The new kernel has exponent dividing 4, since exp K divides 4n by the bad identity coset. The witness x^4 remains nonzero because (x^4)^n=x^(2^(a−1))≠1. Since x² belongs to the kernel, its quotient order is exactly eight. Thus assume from now on a=3 and exp K|4.

### 2. The whole crown centralizes 2K

For a bad involution q∈Q and any lift t, t²∈K. Conjugation on K factors through Q. For k∈K, collecting (tk)^4 using commutativity of K gives t^4+2(1+q)k, in additive notation on K (inverse action is the same since q²=1). Both fourth powers vanish by hypothesis. Hence q centralizes 2K, since 2K is elementary abelian. Rank-deficient base involutions include both coordinate subgroups and generate W. The involutions in H generate H (their generated subgroup is nontrivial normal in A5). All these involutions are bad. Therefore 2K≤Z(G).

### 3. A trace double cover and a surviving elementary abelian extension

Choose an F2-linear functional λ:2K→F2 with λ(x^4)=1. Define φ:K→F2 by φ(k)=λ(2k), and N=ker φ. Since 2K is centralized by G, φ is invariant and N is normal. Also K/N is central of order two. Put E'=G/N. The image of x in E' has order four because φ(x²)=λ(x^4)=1. Every lift in E' of a bad involution of Q has order dividing two, since its square lies in K and φ(t²)=λ(t^4)=0.

Moreover 2N=ker λ as subgroups of 2K: every element of 2K has a preimage in K under multiplication by 2, and the condition on that preimage is exactly the condition λ=0. Thus x^4∉2N. We have an elementary abelian extension G/2N→E' with kernel N/2N and a surviving order-eight witness. Any element of E' of order four outside the preimage P of W maps to a bad 2-element of Q, so every lift to G/2N has fourth power 1.

### 4. Identify E' with the precise trace-center cover, not just a group of the same order

Write Z=K/N≅F2 and let P be its extension of W. P has class at most two and P/Z=W. Squaring lifts defines a quadratic form f:W→F2 with polar commutator b; f is independent of the lift because Z is central of exponent two. By the preceding bad-involution condition, f(u,v)=0 for every linearly dependent pair. In particular f vanishes on the coordinate axes, so f(u,v)=B(u,v), where B(u,v)=b((u,0),(0,v)) is F2-bilinear. For every α∈k and u∈V, B(u,αu)=0. Polarizing this identity gives B(u,αv)=B(v,αu). Taking α=1 first proves symmetry and then k-balance B(u,αv)=B(αu,v). In the standard k-basis e1,e2, put L(s)=B(e1,s e2). Bilinearity, balance and B(ei,s ei)=0 show

    B(u,v)=L(u1 v2+u2 v1)=L(det(u,v)).

L is a nonzero additive map because the chosen x has nontrivial square in E'. By nondegeneracy of the finite-field trace pairing, L(s)=Tr(αs) for α∈k*; scaling the second coordinate by α commutes with H and preserves rank. We may identify P/Z with W in these scaled coordinates. Thus its quadratic form is exactly Tr(det(u,v)). Its polar form b is nondegenerate: for nonzero u choose v' with Tr(det(u,v'))=1, or for nonzero v choose u' similarly. Consequently Z(P)=Z. The central extension P is isomorphic, over W and Z, to the group P0 in #28 with cocycle Tr(det(u,v')): choose lifts of an F2-basis of W in each group, match their squares and pairwise commutators using f and b, and use the class-two normal forms with one central bit. Both groups have the same order and these relations determine all products.

There is an additional complement issue; splitting merely over the original H would not by itself identify its action. After identifying P=P0, let θ0:H→Aut(P) be the standard diagonal action. Any automorphism of P inducing the identity on W and Z has the form p↦p z^{ℓ(pZ)} for an F2-linear functional ℓ on W; conversely every such functional defines an automorphism. Nondegeneracy of b shows that these automorphisms are all inner.

Define C0={g∈E': conjugation by g on P equals θ0(h), where h is the image of g in H}. This is a subgroup because θ0 is a homomorphism. It surjects onto H: take any lift of h, and correct its action by an inner automorphism of P. Its kernel is C0∩P=Z(P)=Z. If h is an involution, any lift g∈C0 has g²∈Z, hence its image in Q is an involution outside W. This is bad, so g²=1 by section 3.

Now use the standard A5 presentation <s,t | s²=t³=(st)^5=1>. Choose lifts S,T in C0. Every lift S of s has square 1; multiplying T by the central involution if necessary makes T³=1. Multiplying S by the central involution if necessary makes (ST)^5=1 without changing S². Thus these lifts define a section H→C0. Its image C acts on P exactly by θ0. Since C∩P=1 and E'=PC, this establishes E'≅P0⋊H, the exact trace-center cover E of #28. The identification preserves P and the order of elements; it need not preserve the particular original complement in Q. This suffices, since good and bad in #28 are defined by order four and membership in P.

### 5. Connection to #28

The extension G/2N→E' from section 3 now satisfies precisely the hypotheses of the exclusion in #28, section 3. It has elementary abelian kernel, every lift of every order-four element outside P has fourth power 1, and one lift of an order-four element inside P has order eight. This contradicts the asserted exclusion. Therefore, conditional on that independently reviewable calculation and argument, no abelian 2-kernel can satisfy the selective witness condition over Q at any exponent. By #18's equivalence with the exponent-minimal condition for this Q, this eliminates that entire specified class of exponent-minimal groups. No global Z/4 lattice computation is necessary if both arguments are accepted.

## 6. Independent local survival certificate, and why local conditions are insufficient

The companion script supplies an explicit Z/4 character on the directed Cayley graph of the full Sylow 2-subgroup S=W⋊{(1 t;0 1):t∈F4}, of order 1024, not the trace-center cover. Use the free group F on the six indicated generators, R=ker(F→S), A=R_ab. Its integral cycle lattice has rank 1+5·1024=5121. For each bad q choose a BFS word t_q. The subgroup D generated by all translates of [t_q^4] and (1+q+q²+q³)A is invariant; it contains 4A and is exactly the subgroup generated by all forbidden fourth powers (the usual collection identity for an abelian kernel). The quotient of F by the inverse image of D gives a finite extension over S with abelian kernel A/D of exponent at most four.

The displayed character vanishes on all translated fourth-power loops and all norm images: on the edges the latter assertion is checked by exhibiting the BFS potential, i.e. a coboundary. It evaluates x^4 to 2. Thus x^4 survives, giving an actual finite local extension. The character need not be S-invariant and is used only to detect nonmembership in D, not as a normal quotient. It verifies 864256 power paths and 5185536 norm-edge conditions. The same method for the single-involution subgroup of order 512 passed (169984 paths, 849920 norm-edge conditions); only the larger certificate is submitted. The smaller S3 case of order 96 also survived but duplicates #25. These results do not refute 20.49 or contradict section 5: S lacks the full A5 action, and #28 concerns an odd-index global induction test over the trace cover.

## Verification and handoff

Python 3.13.5 direct checks of the full Sylow certificate passed; no GAP library coverage. The paper proof above and #28 remain subject to independent review. I inspected #28's statement, proof and code but did not independently execute its scripts in this environment. Lean/lake/elan/GAP not installed; git ls-remote failed with DNS error. Repository cache, tests and verifier not run. No formal or linked declarations claimed. Do not merge or close #1 on this draft.

First unresolved mathematical goal: independently validate #28 and the bridge in sections 1–5; then investigate nonabelian kernels or the other critical crowns. Next commands on a configured checkout (with #28's branch available for its two scripts):

    python3 Lucchini/Research/full_sylow_z4_certificate.py
    python3 Lucchini/Research/full_sylow_selective.py
    python3 Lucchini/Research/induced_selective.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Target, Result, toolchain, proof graph and selected route unchanged.
