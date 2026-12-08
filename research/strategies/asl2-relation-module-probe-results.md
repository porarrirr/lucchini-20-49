# Relation-module computation: partial results, no verdict

Related: [exact test](asl2-abelian-kernel-exact-test.md). The target is X^4 in the Z/4 relation module for Q=(F4^2)^2 semidirect SL2(4). The Cayley graph has 15360 vertices and 46080 oriented labelled edges. Removing a spanning tree and eliminating the independent translates of Y^3 and Z^5 gives a free module of rank 22529 (original rank 30721; 8192 eliminated).

Reproduction: `python3 Lucchini/Research/relation_module_probe.py` (standard library, Python 3.13.5). Optional `--norms` continues the expensive incomplete norm-row exploration; it does not establish closure under Q. Exact arithmetic uses two bitplanes for Z/4 vectors. A row with odd pivot contributes its double to the even relations. The even relations are reduced by GF(2) elimination, then compressed using a basis of the annihilator. The tested subset of relations includes even coinvariants (implied by the norms of forbidden involutions generating Q), chosen fourth powers of all forbidden elements, and one left translate of each forbidden order-4 chosen fourth power by each of the three generators.

Observed output (elapsed seconds on this container, peak RSS in KiB):
```
0.28s basis 22529 tree 15359 removed 8192 rss 154112
0.75s coinvariants 0 odd 0 even 11264 survives True
4.52s coinvariants 1 odd 0 even 20651 survives True
39.61s coinvariants 2 odd 0 even 22521 survives True
40.31s compressed even dimension 8
40.33s forbidden involution lifts odd 0 even 22522 survives True
40.83s all chosen forbidden fourth powers odd 3600 even 22522 survives True
42.44s generator translate 0 odd 6154 even 22522 survives True
51.87s generator translate 1 odd 8791 even 22522 survives True
79.88s generator translate 2 odd 11590 even 22522 survives True
```

A separate local C++ implementation originally mishandled the even prefix of a row before its first odd pivot, incorrectly reporting that the target vanished. That result was discarded. After correcting it the ranks, elimination step counts, and target survival agreed with the Python implementation throughout the 82301-row subset. An additional incomplete norm-row run reached odd rank 21274 and even rank 22522, with target still surviving; no conclusion follows about full membership.

A dual-functional attempt after the 82301-row subset gave a Z/4 functional with value 2 on the target. An independent graph-cochain check against all 3916 forbidden elements found 3600 failing norm tests (49729308 violated edge equations), zero failing chosen lifts, and zero failing involution norms. Thus this functional is **not** a certificate for the full problem. The C++ and dual experiments are supplementary local probes, not committed reproducible certificates; the committed standard-library Python program reproduces the subset calculation only.

## Next decisive computation

Compute full relation membership, or use constraint generation to construct a functional that sends X^4 to 2, kills all chosen fourth powers, and kills every norm N_q M. For a graph-cochain f on directed edges, the norm cochain at q is the sum of f over the four left translates by powers of q. It annihilates every cycle iff it is a vertex-potential gradient, which can be checked using a spanning tree and all remaining edges. Checking all forbidden q, together with the fourth powers and order-3/order-5 cycle relations, gives a complete nonmembership certificate if successful. A failed check supplies a concrete cycle norm to add to the elimination. In the other direction, a linear combination of actual defining relations equalling X^4 would certify membership. Do not infer a counterexample from survival under a subset.

No result on general nonabelian kernels follows. No Lean kernel verification has been performed; local Lean/Lake unavailable and git clone blocked by DNS. No PR opened, in accordance with AGENTS.md. Independent review of the mathematical reductions and complete verification remain necessary.
