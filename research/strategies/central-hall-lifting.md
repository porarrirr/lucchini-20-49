# Lifting an exponent-realizing pair across central and abelian Hall kernels

Scope: mathematical research for [#3](https://github.com/porarrirr/lucchini-20-49/issues/3), target node `target`. Exploration only; no route selection or Lean verification is claimed. The proofs below are elementary; novelty relative to the literature is not asserted.

Write e(X) for the exponent of a finite group X, π:G→Q=G/N for the quotient map, H=⟨a,b⟩≤Q, and P=π⁻¹(H). A lift pair is (x,y) with π(x)=a, π(y)=b. Its subgroup L=⟨x,y⟩ satisfies LN=P. Exponents divide along subgroups and surjective homomorphisms. For any finite extension X of Y by K, e(X) divides e(K)e(Y), because g^e(Y) belongs to K.

## Proposition 1 (exact central-kernel criterion)

If N≤Z(G), then some lift pair generates a subgroup of exponent e(P). Consequently, a fixed quotient pair has an exponent-realizing lift in G if and only if e(P)=e(G). No assumption that H realizes e(Q) is needed for this equivalence.

Proof. Choose any lifts x,y. For each prime p dividing e(N), let p^c be the p-part of e(N). If the p-part of ord(x) is smaller than p^c, choose n_p in N of order p^c; otherwise choose n_p=1. Such an element exists because the exponent is the lcm of all element orders, and taking a power isolates a p-part. Put n=∏n_p and x'=xn. Since all n_p are central, the p-components of x and n commute. If ord(x) has smaller p-part than p^c, their product has order p^c on its p-component (commuting p-elements of unequal orders have product of the larger order). Otherwise the p-component of x is unchanged. Thus e(N) divides ord(x'). Put L'=⟨x',y⟩. Then P=L'N and centrality implies e(P)=lcm(e(L'),e(N)): both subgroups lie in P, and (ln)^m=l^m n^m=1 for m the lcm. Since e(N) divides e(L'), e(P)=e(L'). Necessity follows from L'≤P≤G. ∎

For the failure of the unconditional fixed-pair claim, even with a central minimal normal kernel, see [the explicit order-16 example](../failures/central-minimal-fixed-pair.md).

## Proposition 2 (elementary abelian normal Hall kernel)

Suppose N is a nontrivial elementary abelian p-group and p does not divide |H|. Then at least a fraction 1−1/|N| of all |N|² ordered lift pairs satisfy L∩N≠1.

Proof. Since L maps onto H, a bad pair (L∩N=1) generates a complement of N in P, and each complement gives exactly one such pair: the projection restricted to the complement is an isomorphism. If there are no complements, the result holds immediately. Otherwise fix one, identifying P with N⋊H and writing N additively. Every complement is the graph of a unique cocycle f:H→N, f(hk)=f(h)+h·f(k). Write s=Σ_{k∈H} f(k). Summing over k gives s=|H| f(h)+h·s. Multiplication by |H| is invertible on N; hence f(h)=v−h·v with v=|H|⁻¹s. There are at most |N| choices of v and therefore at most |N| bad pairs. Since |N|>1, at least one pair is good. ∎

This is the complement-conjugacy mechanism in Schur–Zassenhaus, here proved directly for the required case. See also R. Sharifi, [Abstract Algebra, §12.9](https://www.math.ucla.edu/~sharifi/notes/algebra-ch12.html).

## Proposition 3 (abelian normal Hall kernel)

Suppose N is a finite abelian normal Hall subgroup of G (gcd(|N|,|Q|)=1), and e(H)=e(Q). Then some lift pair generates a subgroup of exponent e(G). In fact the fraction of good lift pairs is at least

    ∏_{p | |N|} (1 − 1/|V_p|),

where N_p is the unique Sylow p-subgroup of N, p^c_p=e(N_p), and V_p=N_p/Ω_{c_p−1}(N_p), with Ω_j(N_p)={v∈N_p:v^(p^j)=1}. For N=1 the empty product is 1.

Proof. Write N as the direct product of its characteristic N_p. For each p, define the characteristic subgroup K_p of N as Ω_{c_p−1}(N_p) times all N_q for q≠p. Then N/K_p≅V_p is nontrivial elementary abelian: an element of order p^c_p exists, and the p-th power of any element of N_p lies in Ω_{c_p−1}. Each K_p is normal in P. The quotient P/K_p is an extension of H by V_p. Proposition 2 applies because p does not divide |H|. Thus in P/K_p a fraction at least 1−1/|V_p| of lifts has generated subgroup meeting V_p nontrivially.

Fix arbitrary x,y in P lifting a,b. Every lift pair is (xn,ym), n,m∈N. Its image in P/K_p depends on n,m only via their V_p components. The map N→∏V_p is surjective, with equal-sized fibers; therefore independent choices in the V_p coordinates give the stated product lower bound simultaneously. If the image of L in P/K_p intersects V_p nontrivially, some l∈L lies in N and has nonzero image in V_p (its image in H is 1). Its N_p component is not in Ω_{c_p−1}, so has order p^c_p. This gives e(N_p) | e(L). Hence e(N) | e(L). Also e(Q)=e(H) | e(L) since L maps onto H.

Finally e(N) and e(Q) divide e(G), they are coprime, and e(G) divides e(N)e(Q), so e(G)=e(N)e(Q). Therefore e(G) | e(L) | e(G), as required. ∎

## Consequences for a least-order counterexample

If G is a least-order counterexample to 20.49, every proper quotient satisfies the conjecture. It follows that:

* For every nontrivial normal N, e(G/N) must be strictly smaller than e(G) (if equal, any exponent-realizing quotient pair lifts successfully).
* G has no nontrivial abelian normal Hall subgroup, by Proposition 3.
* If N is elementary abelian of characteristic p and normal in G, then p divides |G/N| and the p-part of e(G) is exactly p times the p-part of e(G/N); all other prime parts are unchanged. Indeed e(G/N) | e(G) | p e(G/N), and the equality case and the Hall case were ruled out.

For a central minimal normal N (so |N|=p), let p^a be the p-part of e(Q), necessarily a≥1 in a least-order counterexample. Define
    W={q∈Q : ord(q)=p^a and t^(p^a)≠1 for a lift t of q}.
For central N of order p, (tn)^(p^a)=t^(p^a), so the definition is independent of the lift. W is nonempty: take the image of an element of order p^(a+1) in G. For an exponent-realizing H≤Q, e(P)=e(G) iff H meets W. The forward implication follows by taking an element of order p^(a+1) in P, and its image must have order p^a (the kernel has order p). The reverse follows from the lifted witness and all the other prime parts inherited from H. Proposition 1 now gives the exact remaining central-kernel obligation: find an exponent-realizing 2-generated H in Q that meets W, or use a different structural argument.

For noncentral elementary abelian N in the overlapping-prime case, the p^a-th power of a lift can depend on the lift; a full-exponent inverse image by itself is not proved sufficient here. Nonabelian minimal normal kernels are likewise not addressed.

## Evidence level and handoff

All statements above are written mathematical proofs, not kernel-checked Lean declarations. No GAP search was used. Existing graph and fixed target remain unchanged. First unresolved mathematical goal for this route: handle a normal elementary abelian p-kernel with p already in the quotient and v_p(e(G))=v_p(e(Q))+1, including the constrained H∩W≠∅ problem in the central case.

Local Lean/Lake and a network-accessible clone were unavailable in this session; run `lake exe cache get` followed by `python3 scripts/verify.py` from a fresh checkout with the pinned toolchain before opening a review PR. Independently review the proofs before deciding whether to add a proof-graph node and formalization obligation.
