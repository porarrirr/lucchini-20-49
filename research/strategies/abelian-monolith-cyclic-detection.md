# Cyclic detection at an abelian monolith

Mathematical research for #3, parent #1 (exploration). This concerns the last elementary abelian layer in [PR #11](https://github.com/porarrirr/lucchini-20-49/pull/11). Unlike the abelian whole-kernel test in [PR #18](https://github.com/porarrirr/lucchini-20-49/pull/18), the intermediate crown kernel K/M below can be arbitrary. The detection and group-structure results are paper proofs; the collection identity is separately formalized in Lean.

## 1. A fixed intermediate quotient: exact lift test

Fix a finite T, a nonzero elementary abelian p-group M with a specified F_p[T]-module structure, and m=p^b, b≥1, the p-part of exp(T). Fix a set F of order-m elements of T that are forbidden to have an order-pm lift. For a crown projection T→Q, F can be taken as the order-m elements whose image lies in any proper subgroup of p-power index in Q. Let w∈T have order m and not belong to F.

For a normalized 2-cocycle c:T×T→M use the extension with multiplication
```
(u,x)(v,y) = (u + x·v + c(x,y), xy).
```
Define N_y=∑_{i=0}^{m−1}y^i on M and P_y(c)=∑_{i=0}^{m−1}c(y^i,y). Then
```
(v,y)^m = (N_y(v) + P_y(c), 1)        (ord(y)=m).
```
Proof: multiply successively by (v,y); at stage i the new contributions are y^i·v and c(y^i,y). Alternatively in any extension, the product of the conjugates x^i u x^(-i) followed by x^m is (u x)^m. The latter group identity is checked in Lean. The vector P_y(c) is y-fixed, since the m-th power of a lift commutes with the lift and conjugation on M is the specified action. Changing the section by b:T→M adds N_y(b(y)) to P_y(c), up to the sign convention for b. Thus its class in M^y/N_y M is the cyclic restriction class: a section over the cyclic subgroup exists exactly when some lift has m-th power one, equivalent to P_y(c)∈N_y M.

Every lift of an order-m element is a p-element of order m or pm. Lower-order p-elements of T lift only to order at most m, since M has exponent p. Consequently:
- **Forbidden y:** all lifts have order at most m iff N_y=0 and P_y(c)=0. If even one y∈F has N_y≠0, no extension works, regardless of c.
- **Witness w:** some lift has order pm iff N_w≠0 or P_w(c)≠0. When N_w≠0, a choice of v suffices for every c; when N_w=0, this is decided by the cyclic restriction.

With all forbidden norms zero, impose P_y(c)=0 for y∈F on normalized cocycles. The homogeneous solution space contains coboundaries. If N_w=0, the test is whether some scalar coordinate of P_w is nonzero on this space. Over F_p this is exactly nonmembership of its row in the span of the cocycle and forbidden rows (row span is the annihilator of their common kernel). This is both necessary and sufficient for the **specified last-layer order conditions**, not for Lucchini 20.49: a group produced by the test could fail other requirements, including the actual monolith condition or the full set of forbidden subgroups if F was underspecified.

## 2. Two structural shortcuts before computing

Assume the group E of the extension has unique minimal normal subgroup M. If E=M⋊T, the kernel of the complement's action on M is normal in E (it is normal in the complement and commutes with M) and disjoint from M, so is trivial. The action of T is therefore faithful and irreducible. A normal p-subgroup of T has nonzero fixed vectors on M (orbit sizes on the finite set M are powers of p; the fixed point count is divisible by p and includes zero). The fixed subspace is T-invariant, so that normal subgroup acts trivially. Thus O_p(T)=1. In particular, for a crown quotient E→Q with p-group kernel K containing M, splitting over M is impossible: K/M would be a normal p-subgroup of T, hence trivial, but then T=Q contains the nonzero normal p-subgroup W. This excludes a splitting at the **monolith**, not merely a splitting of the crown extension with whole kernel K.

If E is nonsplit over M, then O_{p′}(T)=1. Indeed take a nontrivial normal p′-subgroup A of T, let R be its preimage, and choose a complement D to M in R by Schur–Zassenhaus. Conjugacy of these complements by M gives E=M N_E(D), and M∩N_E(D)=M^A: a normalizing element of M must centralize D because commutators then lie in M∩D. The fixed subspace M^A is T-invariant. If zero, N_E(D) would be a complement to M in E. If all of M, then R=M×D and D is characteristic in R, as its set of p′-elements. This would give a nontrivial normal subgroup disjoint from M, impossible. The irreducibility from minimal normality excludes any third case.

A direct way to prune rows: if U≤T is abelian, acts trivially on M and has exponent dividing m, the power map from its preimage to M is additive whenever p is odd or b≥2. The preimage has central commutators of exponent dividing p, and the class-two product formula gives a commutator exponent binom(m,2), divisible by p in these cases. The map descends to U because M is killed by m. In particular a witness in such a U is excluded if it is a product of forbidden order-m elements and elements of order at most m/p of U. The divisibility condition matters: at p=m=2 the square function can be genuinely quadratic.

## 3. Verification and next obligation

The finite test in `Lucchini/Research/cyclic_extension_check.py` takes tables for a fixed T and module M. It implements normalized cocycle equations and the exact row-span criterion over F_p. Examples use groups of order at most 9: a central C2 extension of C2^2 has a single order-four coset; the analogous C2^3 example with only one allowed nonzero vector is impossible; C4×C2 cannot distinguish the two specified order-four cosets after central lifting; C3² cannot grow the order of a sum of two forbidden basis vectors; the transvection examples exercise both norm branches. The solver reconstructs positive witnesses and checks the cocycle equation and the lift-power values directly from the multiplication law. These are local sanity checks, not a search in the full crown. Run `python3 Lucchini/Research/cyclic_extension_check.py`.

For a large fixed T one can reduce the row space to its Sylow p-subgroup S without forgetting fusion conditions. Restriction H²(T,M)→H²(S,M) identifies its image with the stable classes (on S∩gSg⁻¹, restrictions from S and from the conjugate S agree with the coefficient action). Indeed restriction is injective by transfer since [T:S] is invertible, and for a stable class the Mackey double-coset formula gives res cor equal to [T:S] times that class, proving surjectivity onto the stable subspace. Every p-element is T-conjugate into S; for the crown family, forbidden status is conjugacy invariant. Thus one can perform the power tests on S, but not drop the stable-class equations. Implement these equations in the cocycle solver and apply them to a **specified** intermediate quotient T=E/M that survives the current kernel restrictions; no complete family of such T or global calculation is asserted. The direct implementation forms O(|T|³) cocycle rows, so is deliberately scoped to small inputs.

Next command: `lake exe cache get Mathlib.GroupTheory.Exponent && python3 scripts/verify.py`. Target and the selected route remain unchanged.
