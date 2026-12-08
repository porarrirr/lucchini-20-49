# Exponent-preserving pullbacks and a diagonal obstruction

Refs #3 and #1. Role: mathematical research. This is a proved group-theoretic reduction on paper, not a kernel-checked Lean result or a selected route.

## Pullback test

Let α:E → L and π:Q → L be surjective homomorphisms of finite groups. Write
F = {(e,q) ∈ E × Q : α(e) = π(q)}.
For B ≤ Q set E_B = α⁻¹(π(B)) and F_B = F ∩ (E × B). Then

    exp(F_B) = lcm(exp(E_B), exp(B)).

Indeed, F_B embeds in E_B × B, so every element order in F_B divides the displayed lcm. The two component maps are surjective: for e ∈ E_B choose b ∈ B with π(b) = α(e); for b ∈ B choose e ∈ E with α(e) = π(b). Hence both exponents divide exp(F_B), proving equality. In particular, if B < Q, π(B) = L and exp(B) = exp(Q), then F_B < F and exp(F_B) = exp(F). The properness follows from the surjective projection F → Q. This argument does not require E → L to split.

## Crown quotients

For a finite L and A ◁ L, let Q = L_t = {(l_i) ∈ L^t : l_i A = l_j A for all i,j}, with A ≠ 1 and t ≥ 2. Let π be any coordinate projection Q → L. The diagonal B ≅ L is proper (an element of A in just one coordinate lies outside it), maps onto L, and realizes exp(Q): B ≤ Q ≤ L^t and exp(L^t) = exp(L). The pullback test excludes every extension of Q that is pulled back from a surjection E → L along a coordinate projection, including nonsplit E → L. To use the obstruction on an arbitrary extension one must first prove it descends; no such descent is asserted here.

For a split extension G = V ⋊ Q with action factoring through π, take E = V ⋊ L. The map (v,q) ↦ ((v,π(q)),q) is an isomorphism from G to the pullback: multiplication agrees because the action is inflated, and each pair in the pullback has exactly one preimage. Consequently V ⋊ B is a proper subgroup of G with the same exponent.

In particular, suppose A is a nontrivial p-group and V a nonzero irreducible F_p[Q]-module. The kernel of each projection is a normal p-group (isomorphic to A^{t-1}). A finite p-group acting on the finite set V has a number of fixed points congruent to |V| modulo p, since all non-singleton orbits have size divisible by p. Zero is fixed and |V| is divisible by p, so the fixed subspace is nonzero. Normality makes it Q-invariant, so irreducibility makes it all of V. Thus the action factors through the projection and the split extension is not minimal-exponent.

## Cross-characteristic p-group kernels: no descent needed

Let β:G → Q be any surjection with p-group kernel N, and assume the crown base A is an r-group for a prime r ≠ p. Take H = β⁻¹(B) for the diagonal B. As |Q:B| = |A|^{t-1}, also |G:H| is coprime to p, so H contains a Sylow p-subgroup of G and attains the p-part of exp(G). For every prime ℓ ≠ p, each ℓ-subgroup of G embeds in Q under β, while Q is a quotient of G; therefore the ℓ-parts of exp(G) and exp(Q) agree. Since H surjects onto B and exp(B) = exp(Q), H attains all these ℓ-parts too. So H is proper with exp(H) = exp(G), even for nonsplit extensions with arbitrary p-group kernel in this case.

Thus for an abelian r-group crown base, split extensions by an irreducible elementary abelian kernel are excluded in both characteristics. In cross-characteristic the splitting and irreducibility assumptions are unnecessary.

## Scope and next obligation

A smallest counterexample to 20.49 must be minimal-exponent: a proper subgroup of the same exponent would either be a smaller counterexample or supply the missing pair. This excludes the classes above without assuming the quotient itself is minimal-exponent. It does not settle arbitrary nonsplit extensions by same-characteristic kernels, nor the case t = 1. The next obligation is to determine whether, for an irreducible same-characteristic kernel, a nonsplit extension always has an exponent-preserving proper subgroup or yields a counterexample to that auxiliary claim. Keep the note outside the selected route until the remaining implications are checked.

Reference for crown-based powers and their use in the generation problem: [Detomi, Lucchini and Roney-Dougal, §2](https://arxiv.org/abs/1410.7569). This note uses only the explicit fiber-product definition above.
