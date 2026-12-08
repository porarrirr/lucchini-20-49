# p-local monolithic reduction for critical crown quotients

Research for #3 and #1 (exploration); compatible with draft #9 but not dependent on its outer-action obstruction. The reduction is a paper proof. The element-order test used in it is checked in Lean in `Lucchini.Research.PrimePowerQuotient`.

## 1. What survives when taking a quotient

Let π:G→Q=W⋊H be onto, where W=V^t for t≥2 and V is a nonzero faithful irreducible F_p H-module. Set K=ker π, and write p^a for the p-part of exp(G). Assume:
- p^a is strictly larger than the p-part of exp(Q);
- for every proper B<Q with |Q:B| a power of p, the group π⁻¹(B) contains no element of order p^a.

These assumptions hold for exponent-minimal G with such a crown quotient. Indeed each proper p-power-index preimage contains a Sylow ℓ-subgroup of G for every ℓ≠p, so a maximal p-order element there would give a proper subgroup of full exponent. Taking B to be a single copy of V semidirect H, its exponent equals exp(Q) by the coordinate embeddings Q≤(V⋊H)^t and B≤Q. If the p-parts of exp(G) and exp(Q) were equal, π⁻¹(B) would contain a maximal p-order element, a contradiction.

If N◁G lies in K and exp(G/N) still has p-part p^a, both assumptions descend: preimages over B are quotients of the old preimages, so their exponents cannot increase. **This does not require exponent-minimality to descend**, nor that the other prime powers of exp(G) survive.

Pick N maximal by inclusion among these p-exponent-preserving normal subgroups of G contained in K; 1 is eligible. Replace G,K by G/N,K/N, keeping notation. The new K is nontrivial, since exp(Q) has smaller p-part. For every nontrivial G-normal L≤K, the p-part of exp(G/L) is now strictly smaller than p^a. Equivalently every x∈G of order p^a has x^(p^(a-1))∈L: its image is a p-element of order dividing p^a, and it loses order exactly when that power maps to 1. Conversely, every p-element of a quotient lifts to a p-element (use a Sylow p-subgroup of the preimage of its cyclic subgroup), so loss by every x of order p^a indeed precludes p-exponent p^a in the quotient.

## 2. The reduced group is monolithic

Every minimal normal subgroup of the reduced G lies in K. Suppose M is minimal normal and M is not contained in K, so M∩K=1. Its image π(M) is minimal normal in Q: a normal subgroup of Q contained in π(M) pulls back along the isomorphism on M to a G-normal subgroup of M. Every minimal normal subgroup of Q lies in W. In fact, a minimal normal subgroup disjoint from W centralizes W, whereas C_Q(W)=W by faithfulness. The irreducible submodule π(M) therefore has an H-stable complement W' in W by semisimplicity of the direct sum of copies of V.

Let B=W'⋊H and L=π⁻¹(B). Then G=ML because π(M)B=Q and K⊆L, and M∩L=1. Thus G=M⋊L and has a retraction ρ:G→L with kernel M. The maps π and ρ jointly separate points because K∩M=1. For an x of order p^a, π(x) has order dividing p^(a-1). If ρ(x) also had order dividing p^(a-1), then x^(p^(a-1)) would be killed by both maps, impossible. Therefore L contains an element of order p^a, contradicting |Q:B|=|π(M)| being a nontrivial power of p.

Finally any two distinct minimal normal subgroups meet trivially, whereas each minimal normal subgroup here contains the nonidentity power x^(p^(a-1)) from §1. So there is exactly one minimal normal M, contained in K. More precisely, for **every** x of order p^a its top power lies in M and its G-normal closure is exactly M: the closure is a nontrivial normal subgroup of M. The subgroup M is characteristic in this reduced G. This eliminates kernels with two independent minimal normal layers without requiring abelianity or centrality of K.

## 3. Two different remaining cases

* **M abelian.** It is elementary abelian of characteristic p since it contains the nonidentity p-power. Moreover exp(G/M) has p-part exactly p^(a-1): the p-part is smaller than p^a, while exp(M)=p forces the image of an element of order p^a to have order at least p^(a-1). Thus the lowest normal layer is precisely one step responsible for the maximum. This does not make K itself elementary abelian.
* **M nonabelian.** It is a power S^k of a nonabelian simple group S, with p dividing |S|. Its centralizer in G is trivial: that normal subgroup meets M in Z(M)=1 and any nontrivial normal subgroup contains M. Consequently G embeds into Aut(M), and G/M embeds into Out(M). In the critical setting Q is nonsolvable (it is a 3-generated coprimely invariably generated crown quotient, using Detomi–Lucchini–Roney-Dougal Theorem 1.3), so G/M is nonsolvable. Its induced permutation group on the k factors must be nonsolvable, since the kernel embeds into Out(S)^k, solvable by Schreier's theorem. In particular k≥5. Here M need not be the whole crown kernel: Q is a quotient of a subgroup of Out(M), not necessarily a subgroup of it.

The conclusion is conditional on the p-local obstruction, not an assertion that every crown extension is monolithic. It reduces a potential counterexample to the two types above. Next: in the abelian case constrain the p-power map into the irreducible layer M without assuming exponent-minimality of G/M. In the nonabelian case use cycle products of the induced permutation action on S^k to compare p-orders across fibers, keeping the intermediate normal subgroup K/M explicit. Neither case has been eliminated in general.

References: [Detomi–Lucchini–Roney-Dougal, §2 and Theorem 1.3](https://arxiv.org/abs/1410.7569); [Schreier’s theorem, CFSG corollary](https://arxiv.org/abs/2601.19443). No updates to Target or the active route.
