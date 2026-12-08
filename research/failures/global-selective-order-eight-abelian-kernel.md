# Global fourth-power relations obstruct the abelian selective-order-eight extension

Refs #2, #3, #18, #19; graph node target (exploration, not selected). Exact claim tested: Q=(F4^2)^2 semidirect SL2(F4) admits an extension by an abelian kernel of exponent at most 4, with all fourth powers of lifts of BAD 2-elements trivial, and an order-8 lift of a GOOD base pair. The local Sylow-2 test does not refute the claim, but the global universal relation-module test does.

See [the transfer proof, exact hypotheses, commands, and result](../strategies/cyclic-cover-transfer-selective-order-eight.md). The global C++17 run reached membership z^4 in B after 13/21 cyclic-subgroup conjugacy classes, 145933 transferred cycle generators, 329716 row attempts. After the order-2 relations the quotient is C2^30712 x C4^9; the seventh order-4 class inserts an even residual relation containing the target. The remaining eight classes cannot resurrect the killed element. This is exact arithmetic, not random group search; the source is pinned by blob 3463fdb067d3895fbaafe95a8a41a9df351e9315.

Reproduce:
    g++ -O3 -std=c++17 Lucchini/Research/crown_cycle_transfer.cpp -o /tmp/crown-cycle
    /tmp/crown-cycle full
    /tmp/crown-cycle global

Expected outputs: SURVIVES (all relations) for the full Sylow group, KILLED (subset of exact relations) for Q. Lean not run; independent mathematics and code review pending. This rules out the fixed abelian selective-order-eight route, not all extensions or the conjecture. It also rules out the restricted natural SL2(F4) subcrown in larger even-degree fields; the next obstruction is nonabelian kernels or crowns without that subcrown.
