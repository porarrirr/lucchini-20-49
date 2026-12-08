# Two-coordinate support of maximal p-power witnesses in nonsplit crown extensions

Refs #3, #1, and PR #8. Role: mathematical research. Paper proof candidate, not kernel-checked Lean. The selected route is not changed. This treats a part of the same-characteristic nonsplit case left by PR #8, without assuming cohomological descent or a splitting.

## Proposition

Let p be a prime, A a nonzero finite elementary abelian p-group with an action of a finite group H, and Q=A^t ⋊ H with diagonal action and t≥3. Let β:G→Q be a surjection of finite groups with abelian p-group kernel N. Put P=β^{-1}(A^t). Assume N≤Z(P). Then G has a proper subgroup with exponent equal to exp(G).

In particular, the centrality hypothesis holds if N is a nontrivial elementary abelian minimal normal subgroup of G: P is a normal p-group. On the set N, the number of P-fixed points is divisible by p (all non-singleton orbits have size divisible by p), and includes the identity. The fixed subgroup C_N(P) is G-invariant by normality of P, so minimal normality gives C_N(P)=N. Neither the extension nor its restriction to P is required to split.

## Proof

Write A_i for the coordinate copies of A. For a nonempty coordinate set S, let B_S=(⊕_{i∈S} A_i)⋊H, with the same complement H as in Q. Then exp(B_S)=exp(Q): Q embeds into (A⋊H)^t by its coordinate maps, and B_S contains a copy of A⋊H. If S is proper then B_S<Q. For every prime ℓ≠p the ℓ-parts of exp(G) and exp(Q) coincide, since each ℓ-subgroup of G embeds in Q and the quotient exponent divides the group exponent. Thus β^{-1}(B_S) automatically attains all ℓ-parts for ℓ≠p.

Let exp(G)_p=p^e and exp(Q)_p=p^f, where the subscript denotes the prime-power part. If e=f, any singleton S suffices by surjectivity of the restricted quotient. Otherwise put m=p^{e-1}; then p^f divides m. Choose a p-element x of order p^e, and write β(x)=(v_1+...+v_t,h). Choose u_i∈P lifting v_i∈A_i and put y=(u_1...u_t)^{-1}x. Then β(y)=h, and y belongs to the p-group P⟨x⟩ (P is normal and x is a p-element). For S⊆{1,...,t}, put u_S=∏_{i∈S}u_i in increasing order, and

    F(S)=(u_S y)^m.

All F(S) lie in N, because u_S y is a p-element and β(u_S y) has order dividing p^f. Also F(all)=x^m≠1.

Since P/N is abelian and N≤Z(P), P has nilpotency class at most two. Write u_{i,j}=y^j u_i y^{-j} (0≤j<m). Expanding the power gives

    F(S)=[∏_{j=0}^{m-1} ∏_{i∈S} u_{i,j}] y^m.

Reorder the bracketed product from j-first order to i-first order. Each inversion swaps u_{k,j} with u_{i,l} for i<k and j<l; the factor introduced is [u_{k,j},u_{i,l}] (convention [a,b]=aba^{-1}b^{-1}). Every such commutator belongs to [P,P]≤N≤Z(P), so no higher commutator factors occur. Define

    D_i=∏_{j=0}^{m-1}u_{i,j},
    C_{ik}=∏_{0≤j<l<m}[u_{k,j},u_{i,l}]  (i<k).

These are independent of S. In fact D_i∈N because D_i=F({i})(y^m)^{-1}, and y^m=F(∅)∈N. Hence the collected expression is an identity in the abelian group N:

    F(S)=F(∅) · ∏_{i∈S}D_i · ∏_{i<k, i,k∈S}C_{ik}.

If F(S)=1 for all |S|≤2, the empty set gives F(∅)=1, the singletons give D_i=1, and the pairs give C_{ik}=1. This would force F(all)=1, a contradiction. Therefore some S of size at most two has F(S)≠1. If S is empty enlarge the subgroup B_S used below to a singleton, without changing the witness y.

The element u_S y belongs to β^{-1}(B_S) and has order p^e, since its m-th power is nontrivial and no p-element of G has order larger than p^e. By t≥3, we can choose a nonempty proper coordinate set of size ≤2 containing S. Its preimage is proper and, by the first paragraph, attains every prime-power part of exp(G). QED.

## Refinements of the obstruction

The same proof excludes t=2 if the lifts of the two coordinate groups commute (equivalently [β^{-1}(A_1),β^{-1}(A_2)]=1 under N≤Z(P)): all C_{12}=1, so a singleton or the empty set detects the maximal p-power.

For t=2 with N elementary abelian and G minimal-exponent, e>f necessarily, and for any p-element y lifting h∈H, every singleton and the empty-set power must be trivial, since the corresponding preimages have all the other prime-power parts of the exponent. Consequently the entire power map for this fixed y is the mixed term

    (u_1(v)u_2(w)y)^m = C_h(v,w)
      = ∏_{0≤j<l<m}[y^j u_2(w)y^{-j}, y^l u_1(v)y^{-l}].

The notation u_i(v) means any lift in P of v in coordinate i. The displayed commutator expression is independent of those lifts, since N≤Z(P); it is F_p-bilinear in (v,w), by the class-two commutator identities and the elementary abelian structure of the quotients and N. Furthermore the diagonal copy {(v,v)}⋊H is proper and has exponent exp(Q). Its preimage therefore cannot contain a maximal p-power witness. This gives C_h(v,v)=1 for every v, i.e. C_h is alternating when N is written additively. If dim_Fp A=1, the alternating bilinear map is identically zero and t=2 is excluded as well.

There is a further restriction on h. Put d=ord(h), so d divides m, and k=m/d. The commutator terms in C_h depend only on j,l modulo d, since conjugation by y^d is trivial on P/N and N is central in P. In the ordered sum (write N additively), the within-block contributions for blocks of length d repeat k times, and each full cross-block rectangle repeats binom(k,2) times. Thus for odd p and p|k both coefficients vanish in F_p, so C_h=0. For p=2 the same holds if 4|k. In particular, for odd p a maximal witness in a minimal-exponent group of this form requires ord(h)=m, while for p=2 it requires ord(h)≥m/2. These are necessary conditions, not existence claims.

## Consequence for the research problem

A smallest counterexample to 20.49 is minimal-exponent, since any smaller subgroup with the same exponent would supply a two-generator witness by minimality. For any quotient of the displayed form with an elementary abelian same-characteristic minimal normal kernel, multiplicity t≥3 is now excluded; t=2 with commuting coordinate preimages or dim_Fp A=1 is also excluded. No general claim is made that every possible counterexample has such a kernel/quotient. This does not prove the target or eliminate arbitrary longer kernels.

The first remaining obligation for this specific route: for t=2, decide whether the alternating mixed form C_h can be nonzero in an extension satisfying the minimal-exponent hypotheses (or find an exponent-preserving proper subgroup by another argument). In odd characteristic one can restrict to h of order m. The earlier arbitrary quotient-pair lifting obstruction (PR #7) is not used.

Handoff: local environment has no lean/lake/elan executable; git ls-remote to github.com fails DNS resolution. No Lean declaration, graph state or active route is changed. No PR before the AGENTS.md verification step. Next commands on a configured checkout: lake exe cache get; python3 scripts/verify.py. Mathematical review of the note remains required.
