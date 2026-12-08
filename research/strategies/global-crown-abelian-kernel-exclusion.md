# Full ASL2(4) crown: exact exclusion of abelian 2-kernel counterexamples

Refutation research / exploration; #2, #3, parent #1, graph node target. Complements PRs #19 and #20. Paper proof candidate plus exact finite arithmetic, independent mathematical review and Lean verification pending. No selected-route or Target/Result change.

## Claim

Let D=F4, V=D^2, W=V^2=M_2(D), H=SL_2(D), Q=W semidirect H (left matrix multiplication). There is no finite exponent-minimal group G surjecting onto Q with an abelian 2-group kernel. Here exponent-minimal means every proper subgroup has smaller exponent. In particular the abelian 2-kernel counterexample family of PRs #19/#20 is excluded, at every exponent, conditional only on review of the following argument and the exact certificate calculation. This is not an exclusion of arbitrary kernels or crowns.

## Reduction to fourth-power relations

Call a 2-element of Q good iff it is (w,1) with w invertible. Every other 2-element, including 1, is bad. For a bad image (w,h), choose a nonzero D-linear combination f of the two columns such that f(w) lies in (h-1)V. This exists because for h=1 the columns are dependent, and for h != 1 the quotient V/(h-1)V has dimension 1 (all nontrivial 2-elements of SL2(4) are transvections). Under the proper quotient W semidirect H -> V semidirect H induced by f, the bad image is conjugate into H. Odd-order elements of V semidirect H are also conjugate into H (coprime averaging in the preimage of their cyclic image). Consequently if a maximal 2-power witness in G had a bad image, the preimage of H would contain a conjugate of a maximal witness at every prime, contradicting exponent-minimality. Thus all maximal 2-witnesses have good images. Since Q has elements of order 4 with bad image, write the 2-part of exp G as 2^a, a>=3. If K is its abelian 2-kernel then exp K=2^(a-1), because elements of K are bad and the square of a maximal witness has order 2^(a-1).

For a>3 quotient by the characteristic subgroup K[2^(a-3)]; this keeps Q unchanged, maps a good maximal witness to order 8 and all bad 2-lifts to order at most 4. Indeed for a lift g of order 2^c with image order 2^d, its cyclic intersection with this subgroup has order 2^min(a-3,c-d); the quotient order is 2^max(d,c-(a-3)). For a=3 no quotient needed. The new abelian kernel has exponent 4. Normalize a good maximal witness to image I in W by right multiplication of the crown coordinates by an invertible matrix. Take two lifts of the fixed generators of H below. The generated subgroup maps onto Q and retains the witness of order 8; its kernel remains abelian of exponent dividing 4.

Let F be free on x,y,z with images x0=(I,I), y0=(0,[[0,1],[1,1]]), z0=(0,[[0,1],[1,omega]]) (omega^2+omega+1=0). These generate Q (verified by BFS over all 15360 elements). Put R=ker(F->Q), A=R/([R,R] R^4), a free Z/4-module of rank 30721. Let B be the additive span of [f^4] for all words f whose image is bad. Each proposed extension factors through the quotient by these relations, since its kernel is abelian of exponent dividing 4 and bad lifts have fourth power 1. It suffices to show [x^4] in B.

## Transfer-cycle relations and exact certificate

Use the labelled directed Cayley graph Gamma of Q with the three fixed generators. A is the first integral cycle module of Gamma reduced modulo 4. Choose its BFS spanning tree; signed counts on non-tree edges give coordinates in (Z/4)^30721. The forward directed generator edges are distinct edges, including edges corresponding to involutions.

For bad q of order d=2 or 4 consider the quotient graph by LEFT multiplication by <q>. The transfer of a directed edge in the quotient is the sum of its d edges in Gamma. For a closed walk C in the quotient, the vector (4/d)tr(C) lies in B. To see this, identify the quotient graph fundamental group with rho^{-1}(<q>) in F. Choose a word s mapping to q. A walk with voltage q^j differs in abelianization from j times the walk s by a loop from R. Its scaled transfer is a sum of j[s^4] and (1+q+q^2+q^3)[r] for some r in R. The latter equals [(r s)^4]-[s^4] in A with conjugation action (using q or q^{-1} gives the same norm). All these vectors belong to B. The statement does not require the original walk to have generator voltage. For a bad involution, a reference square [s^2] multiplied by 2 is also [s^4] in B.

The computation gives an explicit sum of 14806 order-four transfer cycles and 15197 doubled involution cycles/reference squares equal to [x^4]. The final checker reconstructs every selected cycle from its deterministic BFS source/edge descriptor, adds actual signed edge counts in Z/4, and checks equality with [x^4] in all 30721 coordinates. It does not rely on Gaussian elimination correctness, floating point, or a sampled group search. The certificate contains 30003 rows, 402120 bytes in the tested execution, SHA-256:
81527423b35a9871895d44289b39c7b95fdc68452b969857ec10910e1bf442ff

The relation-module search compressed the doubled involution relations to a 9-dimensional annihilator (rank 30712 of 30721). Five batches of violated order-four cycle constraints produced two independent even residual relations; target was killed at binary order-four rank 30486. A separate slower one-subgroup-at-a-time run also killed the target (78 order-four cyclic subgroups, rank 30543 and two residual constraints). These ranks are partial search ranks, not claimed ranks of the complete order-four relation submodule.

The full Sylow 2-subgroup T (order 1024, six generators) behaves differently: an explicit character A_T -> Z/4 detecting x^4 annihilates all bad fourth-power relations. The independent checker verifies 123 bad involutions and 360 order-four cyclic subgroups, and x^4 value 2. Thus even the full Sylow-local constraints do not suffice to prove the global exclusion. The certificate is selective_wreath_full.hex. This local result is NOT a counterexample to 20.49.

## Consequence for nonabelian kernels

In an exponent-minimal group mapping onto this Q with arbitrary 2-group kernel K, if x is any maximal 2-witness of order 2^a then x^(2^(a-1)) must lie in [K,K]. Otherwise quotient by [K,K] preserves its order, keeps the good/bad order bounds, and has abelian kernel; the same compression and relation identity give a contradiction. No claim of exclusion of nonabelian kernels. The next concrete obligation is to decide whether x^4 can survive in a nonabelian exponent-4 kernel of the relative Burnside extension (first try class-two kernels and commutator corrections to the norm identity), or treat other critical crowns/general kernels.

## Reproduction and handoff

Python 3.13.5, NumPy 2.3.5, g++ 14.2.0, little-endian Linux. Exact group enumeration and modular arithmetic, no GAP SmallGroups search. From the repository root:

    cd Lucchini/Research
    g++ -O3 -march=native -shared -fPIC transfer_verify_proof.cpp -o transfer_verify_proof.so
    python3 transfer_cycle_proof.py global
    python3 transfer_membership_proof.py
    python3 transfer_membership_proof.py global_membership_proof.txt
    python3 selective_wreath_certificate.py full selective_wreath_full.hex

The first search generates order4_proof.txt; the second reconstructs the even relations and produces global_membership_proof.txt; the third checks only the explicit identity. Run without Python -O (assertions required). The local counterparts of these algorithms were executed; the GitHub checkout could not be obtained in this environment (git ls-remote failed DNS), and the uploaded scripts include minor cleanup / a separate verification entry point not rerun from the repository. The local certificate identity was directly checked. The full generated 402120-byte certificate is available from the task artifact; the generator and independent checker are in this branch. No Lean/Lake/Elan/GAP available; lake exe cache get, repository tests and scripts/verify.py: not run. No formal declaration or proof graph link claimed. Draft PR for #5 review; Target, Result, graph and active_route unchanged.

Next on a configured checkout: reproduce the above identity, inspect transfer lemma and hypotheses, then run lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. Formalize the transfer membership lemma and a kernel-checked certificate replay, without using an extra trusted axiom.
