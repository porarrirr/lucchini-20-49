# Arbitrary exponent-preserving quotient pairs need not lift

Issue #2; graph node `arbitrary-quotient-pair-lift`. Role: refutation research. This is a counterexample to an auxiliary claim, **not** to Kourovka 20.49.

## Exact claim and counterexample

Claim (false): for any finite group G, normal N, and a,b in Q=G/N with exp(<a,b>)=exp(Q), some lifts x,y have exp(<x,y>)=exp(G).

Use additive notation for cyclic factors. Let G=C4 × S3, N={0,2} × {1}, Q=C2 × S3, and pi(c,s)=(c mod 2,s). Put a=(0,(12)), b=(0,(123)). Then H=<a,b>={0}×S3, exp(H)=6=exp(Q), while exp(G)=12. Every lift pair lies in P=pi^(-1)(H)={0,2}×S3, of exponent 6. Its generated subgroup K maps onto H, so exp(H) divides exp(K) and exp(K) divides exp(P), forcing exp(K)=6. Thus all four lift pairs fail, even though their quotient entries have coprime orders 2 and 3, N is central of prime order, and G itself is two-generated: (1,(123)), (0,(12)) generate G since the cube of the first is (3,1), which generates C4. In particular G is not a counterexample to the target.

## Exact repair for prime-order kernels

Let N be normal of order p in a finite group G. Write Q=G/N, E=exp(Q), assume k=v_p(E)>=1 and exp(G)=pE. Define D to be the elements q of Q of order p^k such that x^(p^k) is nonidentity for a lift x of q.

This definition does not depend on the lift: pi^(-1)(<q>) is a p-group of order p^(k+1), and acts trivially by conjugation on N because Aut(Cp) has order p-1. Hence (xn)^(p^k)=x^(p^k) for n in N. D is nonempty by the p-part of exp(G).

For an exponent-preserving pair a,b in Q with H=<a,b>, and any lifts x,y, put K=<x,y>. Then exp(K)=exp(G) **if and only if** H intersects D. Indeed pi(K)=H, so E divides exp(K), which divides pE. If q in H intersects D, a lift in K has order p^(k+1), forcing exp(K)=pE. Conversely if exp(K)=pE, take an element z of K of order p^(k+1) by extracting the p-part of an element's order. Its quotient image has order exactly p^k (kernel has order p), and lies in H intersect D. This proves an all-or-none lifting criterion, not existence of a suitable pair in Q. If exp(G)=E then every lift of every exponent-preserving pair works by divisibility; k=0 is not covered by the D criterion.

The first remaining mathematical goal for this route is existence of an exponent-preserving pair whose subgroup meets D (or a different route for general normal kernels). The counterexample rules out choosing an arbitrary exponent-preserving pair. In the example D consists of the order-two elements with nonzero C2 coordinate, so H misses D.

## Reproduction and scope

Run `python3 research/failures/quotient_lift_counterexample.py`. Python 3.13.5, exhaustive enumeration of all 24 elements of this explicit G, all 12 quotient elements, and the four lifts of this specified ordered pair. No GAP/SmallGroups library search was performed. Observed output:

    Python 3.13.5
    G order/exponent: 24/12; Q: 12/6; H: 6/6; preimage: 12/6
    All four ordered lift-pair exponents: [6, 6, 6, 6]
    A two-generator pair for G verified.

The optional Lean helper in Lucchini/Research/QuotientLift.lean is an unverified candidate for the subgroup inclusion divisibility step, not a formalization of the example. Lean/Lake are absent from the execution environment and network checkout is unavailable. No final theorem, selected route, or existing formal claim is changed. Next command from a checkout with the pinned toolchain: `python3 scripts/verify.py`.

## Literature context

Detomi, Lucchini and Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, https://arxiv.org/abs/1410.7569, Theorems 1.2–1.3 and discussion following them: the known three-generator bound and soluble two-generator case do not imply arbitrary pair lifting. The paper also notes minimal exponent is not inherited by quotients.
