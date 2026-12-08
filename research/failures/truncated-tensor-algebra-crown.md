# Failure of two truncated tensor-algebra counterexample constructions

Issue #3 / #1; exploratory mathematical research, auxiliary failed construction. See local condition (LC) in [the companion note](../strategies/homocyclic-kernel-involution-obstruction.md). This does not refute 20.49 or exclude general group extensions.

Let H=SL2(4), V=F4^2, W=V^2, Q=W semidirect H. The intended construction is an algebra group P=1+J, G=P semidirect H, with J a quotient of the free nonunital associative F2 algebra T(U) truncated to degrees 1 through 4 (all products of five letters zero). The map J->W is induced by the degree-one module surjection U->W. H acts linearly on U and by algebra automorphisms on the tensor algebra. We considered precisely two U:

1. U=W, dimension 8 over F2, diagonal H-action;
2. U=W+F2 as vector spaces, dimension 9, with H-action (v1,v2,t)->(h v1,h v2,t+Tr(q(h v1)+q(v1))), q(a,b)=ab in F4. The correction is F2-linear in v1 because h has determinant 1, so q(hv)+q(v) consists of square terms; the cocycle identity follows by telescoping. This is a nonsplit extension on the first coordinate: a splitting would give an F2-linear functional l with Tr(q(v))+l(v) constant on the nonzero vectors (H is transitive). Its polar would then be constant on distinct nonzero vectors, impossible since the actual polar Tr(det(v,w)) is nondegenerate and takes both values there.

An admissible algebra quotient must respect the map to W and H-action; its kernel as an algebra ideal lies in the kernel of this map. To produce a counterexample by the local criterion, we seek an element of order 8 in P projecting to full rank and demand order at most 4 for every 2-element with forbidden image in Q. In characteristic 2, (1+x)^4=1+x^4. In our truncated algebra the fourth power of any x is exactly that of its degree-one component u, as every monomial involving a component of degree >=2 has total degree >=5. Thus a full-rank witness must come from a linear lift u.

We impose only the following necessary relations on the ideal:

* u^4=0 for each u in U with rank-deficient image (including kernel vectors).
* For every nonidentity involution h in H and every u in U, (u+h(u)+u h(u))^2=0. Indeed the square of (1+u,h) equals (1+u+h(u)+u h(u),1); this element's fourth power in G must be trivial because its H-component is nontrivial.

These relations are stable under H. The computed subspace is their two-sided ideal span, using exact F2 bitsets and repeatedly multiplying every new basis vector of degree <4 on the left and right by each generator. Reduction uses lowest-set-bit pivots; each newly inserted reduced basis vector adds an independent relation; closure under generators gives closure under multiplication by all algebra elements. No other group identities or restrictions are used. Membership of all full-rank u^4 is then tested in the resulting ideal. An ideal containing the necessary relations must contain this ideal.

Results (Python 3.13.5, exact arithmetic, no GAP or SmallGroups library):

| U | ambient dim | ideal rank after deficient fourth powers | full-rank lifts surviving initially | final ideal rank | full-rank lifts surviving final |
|---|---:|---:|---:|---:|---:|
| split, dim 8 | 4680 | 75 | 180 | 4443 | 0 |
| nonsplit, dim 9 | 7380 | 142 | 360 | 7032 | 0 |

All 15 involutions and all 256 or 512 linear lifts, respectively, were used. Reproducible commands from repo root:

    /usr/bin/time -f 'peak RSS %M KiB' python3 Lucchini/Research/algebra_crown_obstruction.py
    /usr/bin/time -f 'peak RSS %M KiB' python3 Lucchini/Research/algebra_crown_obstruction.py --nonsplit

Representative local runs: 3.000s / 98972 KiB RSS and 9.673s / 102936 KiB RSS, respectively (including interpreter/environment). This is a finite vector-space computation, not a search over all groups or all modules. No approximate calculations.

The failure is precise: already these necessary relations annihilate every possible eighth-order witness in these two degree-four tensor-algebra families. A different non-split module, algebras with products of five or more letters, higher exponent constructions, or non-algebra groups are not ruled out. For arbitrary abelian exponent-4 group extensions the next route is the finite relation-module test in the companion addendum. This script is not a Lean proof and has not undergone independent review. No graph change or formal declaration.
