# Fixed-pair exponent lifting is false even for a central Frattini kernel

Issue: [#2](https://github.com/porarrirr/lucchini-20-49/issues/2).
Affected graph node: `target` (exploratory obstruction only; no selected route).
Role: refutation research. This is not a counterexample to Problem 20.49.

## Exact auxiliary claim

For every finite group G, every normal subgroup N, and every ordered pair
(a_bar,b_bar) in G/N such that exp(<a_bar,b_bar>) = exp(G/N), there exist
lifts a,b with exp(<a,b>) = exp(G).

## Counterexample and proof

Use additive notation. Take G = C4 x C2 x C2, N = <(2,0,0)>.
The quotient map pi reduces the first coordinate modulo 2; G/N = C2^3.
The kernel has order 2, is central, is minimal normal, and is exactly
Phi(G) (the Frattini subgroup of a finite abelian 2-group is 2G).

The quotient pair (0,1,0),(0,0,1) is linearly independent over F2.
It generates a subgroup of exponent 2 = exp(G/N). Each lift pair is
((2i,1,0),(2j,0,1)) with i,j in {0,1}. Both lifts have order 2.
Since G is abelian, their generated subgroup has exponent 2.
But exp(G) = 4. Thus all four lift pairs fail.

In fact, for any pair in the quotient, a lift pair has exponent 4
if and only if at least one of the two first coordinates in the
quotient equals 1. If neither does, every lift has even first
coordinate and is killed by 2. Otherwise every lift of the corresponding
element has odd first coordinate and order 4. The failure is independent
of the choice of lifts.

More generally, for any prime p and e >= 2, let
G = C_(p^e) x C_(p^(e-1)) x C_(p^(e-1)) and
N = <(p^(e-1),0,0)>. Then exp(G/N) = p^(e-1).
The two standard generators of the last two factors in the quotient
achieve that exponent. Every lift belongs to the direct product of N
and the last two factors, which has exponent p^(e-1), not p^e.
Here N is central, minimal normal and contained in Phi(G).
The full conjecture does hold for these examples: the first factor
already has the full exponent.

## Reproduction and scope

Run from the repository root:

    python3 Lucchini/Research/central_lift_obstruction.py

Python 3.13.5, observed output:

    eligible=63, no_lift=15, independent=42, independent_no_lift=6, lift_pairs=252

The script enumerates all 64 ordered quotient pairs, retains the 63
whose generated subgroup has full quotient exponent, and checks all
four lifts of every retained pair. Of the 42 linearly independent
pairs, six have no successful lift. Coverage: this one explicit
extension, not the GAP SmallGroups library or all groups of order 16.
The parameterized family is established by the mathematical proof,
not by enumeration. No GAP or Lean execution was performed.

## Consequence for route selection

A proof using induction on G/N cannot lift an arbitrary pair chosen
solely for its quotient exponent, even when the kernel is a central
minimal normal subgroup inside the Frattini subgroup. It must impose
an additional condition on the quotient pair, or change the pair.
This obstruction does not show that the existential statement
"some exponent-achieving quotient pair has a successful lift" is false.
The examples have successful pairs and are not minimal counterexamples
to the original conjecture.

The target, graph, status and verification files remain unchanged.
Full repository verification was unavailable in the execution
environment (no Lake/Lean and no network checkout); the Python check
is standalone and passed. Before opening a PR, run
`python3 scripts/verify.py` on this branch with the pinned toolchain.
