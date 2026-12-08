# Central extensions of the ASL(2,4) crown are not minimal-exponent groups

Role: mathematical research; issue [#3](https://github.com/porarrirr/lucchini-20-49/issues/3), parent [#1](https://github.com/porarrirr/lucchini-20-49/issues/1). Graph node: `target` (exploration only; no new formal node or selected route).

## Statement

Write V = F_4^2, H = SL_2(F_4), W = V ⊕ V, with the diagonal H-action, and Q = W ⋊ H. For **every finite group G** admitting a surjection f:G → Q with central kernel K, there is a proper subgroup M<G with exp(M)=exp(G).

In particular, no such central extension can be a minimal-by-order counterexample to Kourovka 20.49. This is not a claim that every such G has a two-generator same-exponent subgroup; a proper subgroup M has been exhibited, without a bound on d(M).

Detomi–Lucchini–Roney-Dougal, [Coprime invariable generation and minimal-exponent groups](https://arxiv.org/abs/1410.7569), Proposition 3.1, show that Q is a three-generated coprimely invariably generated group, but Q itself is not minimal-exponent. The argument below excludes all its finite central extensions, not just the split crown.

## Proof

For a prime ℓ dividing exp(G), let e_ℓ be the largest integer such that ℓ^{e_ℓ} divides exp(G). There exists an element of order ℓ^{e_ℓ}: choose an element whose order attains that valuation and take its prime-power part. If a subgroup contains one such element for every prime, its exponent equals exp(G). In particular, in a minimal-exponent group every set of these witnesses, even after independent conjugation, generates the entire group.

Let K_2 be the Sylow 2-subgroup of the finite abelian group K, with exp(K_2)=2^k (k=0 for K_2=1).

**Lemma 1 (bound on witnesses above W).** If x is a 2-element of G with f(x)∈W, then |x| ≤ max(4,2^k). Indeed x²∈K_2, so for k≤1 the bound follows directly.

For k≥2, let T={z∈K_2:z^{2^{k-1}}=1}. For each w∈W choose a 2-element lift x of w (take the 2-part of any lift). Define s(w)=x²T∈K_2/T. This is independent of the lift: two 2-element lifts differ by an element z∈K_2, and z²∈T. In f^{-1}(W), commutators belong to K and are central. Since x²∈K, [x,y]²=[x²,y]=1 for lifts x,y. Thus [x,y]∈T. The class-two identity (xy)²=x²y²[y,x] also shows that xy is a 2-element, so s(w+w')=s(w)s(w'). Conjugation in G fixes K pointwise, hence s(hw)=s(w) for h∈H. Choose h₀=diag(ω,ω^{-1}) where ω∈F_4^× has order 3. The linear map h₀−1 is invertible on W. Consequently s vanishes on all of W: s((h₀−1)w)=1 for every w. Therefore x²∈T and x^{2^k}=1. This proves Lemma 1.

**Lemma 2 (choice of the 2-witness).** The group Q has an element of order 4: take a nonidentity unipotent involution h∈H and v∈V with (1+h)v≠0; then ((v,0),h)²=((1+h)v,0)≠1. Thus e_2≥2, and such an element has a 2-element lift of order at least 4.

Choose a 2-element x of maximum order 2^{e_2}. If f(x)∉W, keep it. If f(x)∈W and k≥2, Lemma 1 gives 2^{e_2}≤2^k; the opposite inequality follows from K_2≤G. Replace x by a central element of order 2^k. If f(x)∈W and k≤1, Lemma 1 gives e_2=2; a 2-element lift of the order-4 element above has order exactly 4 and has image outside W. We have therefore arranged that f(x) is either 1 or has nontrivial H-coordinate.

**Lemma 3 (diagonal-submodule obstruction).** Every nontrivial 2-element h of H has order 2 and rank(h−1)=1 over F_4. To see this, a 2-power order matrix in characteristic 2 has only eigenvalue 1, so its size-two Jordan blocks give (h−1)²=0; h≠1 implies rank 1. If f(x)=((v₁,v₂),h) with h≠1, conjugating by an element of W permits independent addition of vectors in (h−1)V to v₁ and v₂. Choose a one-dimensional F_4-linear complement D of (h−1)V and arrange v₁,v₂∈D. They are linearly dependent over F_4. Hence there exist a,b∈F_4, not both zero, such that a v₁+b v₂=0. Put U={(u₁,u₂)∈W:a u₁+b u₂=0}. This is a proper H-invariant subspace of W. After conjugation, f(x)∈U⋊H. If f(x)=1, take any such U.

For every odd prime ℓ, choose a maximal-order ℓ-element y_ℓ in G. Its image in Q is conjugate into H by an element of W. Here is a direct proof. If f(y_ℓ)=(v,h), then h has odd order m. Since W is a 2-group, (v,h)^m=1 (its order is both odd and a power of 2), so (1+h+…+h^{m−1})v=0. Over F_4 the averaging operator m^{-1}(1+h+…+h^{m−1}) is the projection onto the fixed subspace of h, with kernel (h−1)W. Therefore v∈(h−1)W, which is exactly the condition for conjugation into H. This also covers h=1, when v=0.

Lift each conjugating element in Q to G. Independent conjugation preserves every witness's order. All adjusted witnesses now belong to M=f^{-1}(U⋊H). The subgroup M is proper because f is onto and U<W. It contains one maximal prime-power order element for every prime in exp(G), so exp(M)=exp(G). QED.

## Scope and remaining obstruction

- No restriction on |K| or on its exponent; centrality is essential in Lemma 1.
- No GAP/SmallGroups search was used; this is an abstract argument for a specified infinite family.
- The argument does not rule out a noncentral extension of Q. If G has a noncentral kernel, commutators and squares in the preimage of W need not obey the class-two identity used above; the map s need not be well-defined or H-invariant.
- The general abelian-crown route is a separate task. The proof here uses the two-dimensional natural F_4-module and the fact that every nonidentity 2-element of H has rank(h−1)=1.
- A least-order counterexample must be minimal-exponent, since any proper subgroup of equal exponent would either give the desired two-generator subgroup or be a smaller counterexample. Thus the exact mathematical delta is exclusion of all central extensions of this specific crown from the minimal counterexample search.

## Verification and handoff

Base main: 5e19a3f589bed4d0ae6269dc0996408eebb905f8. This is a paper proof candidate, not a Lean-certified declaration. No changes to the proof graph, Target.lean, verifier, or active route. Local checkout failed (DNS could not resolve github.com), and lean/lake/gap are absent from this runtime. Accordingly the required pre-PR verification cannot be run here; do not mark formal or close the parent issue. Next command in a proper checkout: `python3 scripts/verify.py`. First unresolved mathematical goal for this concrete family: treat noncentral kernels, or establish a replacement for Lemma 1.
