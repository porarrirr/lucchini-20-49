# Refuted: arbitrary exponent-achieving quotient pairs lift

Issue [#2](https://github.com/porarrirr/lucchini-20-49/issues/2), parent [#1](https://github.com/porarrirr/lucchini-20-49/issues/1). Role: refutation research. Status: **refuted** for the auxiliary statement only; target remains open. No selected proof route or formal claim is changed.

## Exact claim

For every finite group G, normal subgroup N, and a-bar,b-bar in G/N with exp(<a-bar,b-bar>) = exp(G/N), there exist lifts a,b with exp(<a,b>) = exp(G).

## Counterexample

Take G = D8 x C2, where D8 = <r,s | r^4=s^2=1, srs=r^(-1)> has order 8 and t generates the central direct factor C2. Put N = <r^2>. It is central of order 2, hence a minimal nontrivial normal subgroup. G/N = C2^3; exp(G)=4 and exp(G/N)=2. Set a-bar=sN and b-bar=tN, independent nonidentity elements. Their subgroup B has order 4 and exponent 2.

The full preimage of B is <r^2,s,t> = C2^3: each generator is an involution and they commute; the three generators are independent by the normal forms r^i s^j t^k. Every possible lift of either coset lies in this preimage. More explicitly a is s or r^2s, and b is t or r^2t. Every pair generates a subgroup of order 4 and exponent 2, never 4. This refutes the auxiliary claim even with central minimal normal N and an independent quotient pair. It does not refute 20.49, since <r,s> has exponent 4.

## General obstruction and surviving route

Let pi:G -> G/N, B=<a-bar,b-bar>, and H=<a,b> for any lifts. Then HN=pi^(-1)(B), since their images equal B. If N is central, HN consists of commuting products h n, so exp(HN)=lcm(exp(H),exp(N)): the lcm annihilates every such product, and the reverse divisibility follows from subgroup inclusion. Moreover exp(B) divides exp(H) by surjectivity. Consequently if exp(N) divides exp(B), then

    exp(H) = exp(pi^(-1)(B))

for every choice of lifts. In this case either all lifts succeed or none succeed; changing lifts cannot repair a bad quotient subgroup. In particular, if exp(B)=exp(G/N) and exp(N) divides exp(G/N), choosing a successful quotient pair requires finding B whose full preimage already has exponent exp(G). This is an exact conditional equivalence, not an existence proof. The counterexample shows that exponent equality in the quotient does not ensure the preimage condition. The route using a suitably chosen quotient pair remains open.

## Reproduction

No GAP or group library was used. The Python module explicitly enumerates the 16 normal forms of G and 8 of its quotient, multiplies them by the semidirect-product law, computes orders by repeated multiplication, and enumerates all four possible pairs of lifts. This is an exhaustive check of this particular example only, not a search of all groups of order 16. Python 3.13.5:

```sh
python3 Lucchini/Research/central_lift_obstruction.py
```

```text
(0, 1, 0), (0, 0, 1): |H|=4, exp(H)=2
(0, 1, 0), (2, 0, 1): |H|=4, exp(H)=2
(2, 1, 0), (0, 0, 1): |H|=4, exp(H)=2
(2, 1, 0), (2, 0, 1): |H|=4, exp(H)=2
PASS: all four lifts fail; original conjecture holds for G
```

No Lean theorem is claimed; the execution environment lacks Lean/Lake and cannot resolve github.com for a checkout. The required full verifier has not been run. The target, proof graph and status are unchanged (exploration only). Next: on a configured checkout, run the Python command above, then `python3 scripts/verify.py` before submitting a PR. Review the preimage condition as a possible obligation for #3; the first remaining mathematical goal is existence of a suitable quotient pair, not arbitrary lifting.
