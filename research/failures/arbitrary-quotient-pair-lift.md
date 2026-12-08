# Arbitrary exponent-preserving quotient pairs do not always lift

Issue [#2](https://github.com/porarrirr/lucchini-20-49/issues/2); graph node
`arbitrary-quotient-pair-lift`. Role: refutation research. Status: **refuted**
by the elementary proof below, independently checked by exhaustive arithmetic.
This is NOT a refutation of Kourovka 20.49.

## Exact auxiliary claim

For every finite group G, normal subgroup N, and a,b in G/N such that
exp(<a,b>) = exp(G/N), there exist lifts x,y with exp(<x,y>) = exp(G).
This remains false even if N is central, minimal normal, and Frattini,
and a,b are independent nonidentity elements of the quotient p-group.

## Counterexample and proof

For any prime p, use additive notation:
G = C_(p^2) × C_p × C_p, N = <(p,0,0)>. The quotient map is
pi(x,y,z) = (x mod p,y,z), onto Q = C_p^3, with kernel N.
Here exp(G)=p^2 and exp(Q)=p. N is central and minimal normal
(order p); N=pG is the Frattini subgroup of this finite abelian p-group.

Let a=(0,1,0), b=(0,0,1) in Q. They generate a subgroup of order p^2,
of exponent p, maximal among two-generated subgroups of Q.
Every lift lies in K=pC_(p^2) × C_p × C_p, which has exponent p.
Hence every pair of lifts generates a subgroup of exponent p
(the image already has exponent p). No pair has exponent p^2.
In contrast (1,0,0) in G has order p^2, so this G satisfies the target.

More generally an arbitrary pair in Q with full exponent admits a full-exponent
lift exactly when at least one first coordinate is nonzero: in that case
every lift of that element has order p^2. In particular maximizing the order
of the two-generated quotient subgroup does not fix the failure.

## Exact obstruction for a central prime-order kernel

Suppose N is central of order p, Q=G/N, E=exp(Q), and p divides E.
For q in Q define Phi(q)=g^E in N for any preimage g. This is a well-defined
function (not asserted to be a homomorphism): (gn)^E=g^E n^E=g^E.
For any H=<x,y> mapping onto K=<a,b> of exponent E, E divides exp(H);
also exp(H) divides pE since every h^E belongs to N.
Consequently exp(H)=pE iff some q in K satisfies Phi(q) != 1.
Indeed if Phi is trivial throughout K then all h^E=1, hence exp(H)=E.
Otherwise lift such a q to h in H; h^E != 1, so exp(H) cannot equal E.
The criterion depends only on K, not on the chosen lifts.
The same argument with H=G shows exp(G)=pE iff Phi is not identically 1.

Thus in this special central-extension case, if the exponent increases,
a proof must select a full-exponent quotient pair whose generated subgroup
meets the nontrivial-power locus. Induction providing just an arbitrary pair
does not do this. If the quotient exponent equals exp(G), any lift of a
full-exponent pair works by quotient and subgroup exponent divisibility.
The argument does not cover general noncentral kernels.

## Reproduce the concrete case p=2

From the repository root:

```sh
python3 research/failures/quotient_lift_counterexample.py
```

Executed with Python 3.13.5; no GAP or group library used. Coverage is exactly
G of order 16, Q of order 8, all 64 ordered quotient pairs, and every lift
of each exponent-attaining pair (four possible lifts per pair; an existential
test can stop at the first success). The specified pair has all four lift
exponents equal to 2. Output:

```
|G|=16, |Q|=8, exp(G)=4, exp(Q)=2
specified lift exponents: [2, 2, 2, 2]
exponent_pairs=63
no_lift=15
independent_pairs=42
independent_no_lift=6
All checks passed; this is not a counterexample to the target.
```

Representative /usr/bin/time run: elapsed 1.05 s, reported peak RSS 95888 KiB
(includes this execution environment's overhead). Not a general finite-group
library search or a proof of the target.

## Lean and verification

`Lucchini/Research/QuotientLiftObstruction.lean` provides a candidate general
bounded-fiber obstruction (not the formalized concrete counterexample).
The graph marks only the mathematical auxiliary claim refuted, not formal.
Base: `5e19a3f589bed4d0ae6269dc0996408eebb905f8`. The original generator and verifier were reproduced
from the base blobs (hashes matched). The status generator and its --check
passed on a reconstructed working snapshot. The verifier passed its initial
fixed-target/source/graph checks and stopped at lake build:
FileNotFoundError: No such file or directory: 'lake'. The environment has
neither Lean nor Lake and cannot clone GitHub by git. No Lean kernel
verification or full checkout build is claimed; run CI or the commands below.

```sh
lake exe cache get
python3 scripts/verify.py
```

First outstanding mathematical obligation: establish a valid replacement
lifting criterion that supplies a full-exponent quotient subgroup meeting
the required power witnesses, or find a target-level counterexample.
No selected route is changed; the target remains open.
