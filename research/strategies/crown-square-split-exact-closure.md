# Agent 01: split exact augmented closure for the exponent-120 branch

Refs #1, #3, #18, #54, #93, #96. Graph node target; exploration; independent refutation research. Base: current main at branch creation. The collector, graph transfers, and marking in crown_square_split.cpp are copied from #96 at be74fb58d2138b2102651ee06314a8bf9e441bda; new code is the split central closure, direct mixed-norm computation, and parity action checks. No change to Target, Result, the graph, toolchain, CI, or verifier.

## Exact split lemma (paper-level candidate)

Use #96's notation: R is the free relation kernel, A its binary Schreier parity space, L:A -> U the binary quotient, D=ker L. B=A x Gamma(U) has product (a,z)(b,t)=(a+b,z+t+c(La,Lb)). E=D x Gamma(U) is central elementary abelian in B. The free-group action on E is linear and its restriction to Z=0 x Gamma(U) is the functorial Gamma action; assume L has F-invariant kernel. Let S be the normal closure of the genuine forbidden fourth-power rows in E.

Choose independent genuine augmented rows f_i from the transfer seeds and their conjugates such that their parities form a basis of D. Let T=span(f_i), a linear section of E -> D. Define rho(x)=x+T(parity(x)). Then rho is a linear projection onto Z and E=T direct-sum Z. For each free generator g, impose rho(g f_i) in Z. Also impose rho(r) for every remaining seed row r and all requisite constant and single-lift fourth powers. Include the mixed norm rows described below. Let C be the smallest Gamma-action invariant subspace of Z containing these pure central rows.

Then T+C is exactly S. Indeed, each frame row and every pure row used to construct C belongs to S (mixed rows are combinations of genuine fourth powers). Conversely T+C contains all supplied seed rows, and it is stable under the free generators: g f_i = T(parity(g f_i))+rho(g f_i); g C is contained in C. In finite dimension stability under an invertible generator also gives stability under its inverse. Thus all conjugates of the selected rows are included. The additional lift argument below proves that those rows kill every forbidden fourth power, not just a subset. This proves equality, subject to verifying the transfer frame and module hypotheses. No need to track or translate a long original word when a pure central pivot is added.

This can be implemented incrementally: before the frame is complete, each new independent parity row is queued, with its raw path, and only its three generator translates are processed. Each dependent row is reduced using the existing frame to a pure central residual. Once the parity rank reaches dim D and the frame queue is exhausted, every frame defect is accounted for. Prior pure residuals remain pure and in the exact span even as the frame grows. All pure rows are then closed in Z, not in the augmented space.

## All forbidden lifts, without collecting long pair words

In the quotient by the transfer frame and its defects the kernel K is a finite class-at-most-two 2-group of exponent dividing four with Frattini quotient U. Hence the dim U retained Schreier lifts generate K, by the Burnside basis theorem. For a forbidden representative q and lift t, set alpha=conjugation by t and N(r)=r alpha(r) alpha^2(r) alpha^3(r). Then (rt)^4=N(r)t^4. The norm has zero projected parity by the transfer conditions (for involutions this holds because q^2=1). It therefore lies in E, so the norm values commute and have order dividing two. For all r,s,

    N(rs)=N(r)N(s) * product_{0<=k<l<=3}[alpha^k(s),alpha^l(r)]

where inversion of a commutator does not matter, since all commutators have exponent at most two. This follows by collecting the eight factors, moving each alpha^k(s) past later alpha^l(r). Its defect depends bilinearly only on the projected parities. In particular the pure central mixed row is

    sum_{k=0}^2 polar(q^k L(s), sum_{l=k+1}^3 q^l L(r)).

Impose the constant t^4, the fourth powers of each basis lift times t, and the mixed rows for every ordered pair of basis lifts, INCLUDING equal pairs. The latter rows are genuine linear combinations of the constant, single and pair fourth powers. By bilinearity they kill the defect for all pairs r,s; then N is a homomorphism and the single rows kill it on the generators of K. Thus all lifts over q have fourth power one. The normal closure accounts for the entire conjugacy class. The identity fiber already has exponent at most four. This reasoning uses a class-two kernel, not a class-two base preimage, and does not assert that an arbitrary restricted-set survivor is a counterexample.

The implementation visits all 6 forbidden involution and 15 forbidden order-four conjugacy representatives, 21*173=3633 single and 21*173^2=628509 mixed tests if no early membership proof is found. Frame seed construction remains #96's transfer method. It verifies the parity action on all 3*30721 original generator images before the pair phase. An early KILLED result is a sufficient membership witness under the exact generated basis hypothesis; COMPLETE SURVIVES is meaningful only after the final pure central closure is exhausted.

## Fast central action

Over F2 identify Gamma(U) linearly with symmetric d-by-d matrices by gamma(v) -> vv^T and polar(e_i,e_j) -> E_ij+E_ji. These elements span all symmetric matrices, and d(d+1)/2 is the exact dimension. If M acts on U, its central action is X -> M X M^T. The code computes this via two row transformations and a transpose. For each M precompute the image of every 8-bit chunk of U; a row transform needs ceil(d/8) XORs of d-bit vectors. At d=173 this is 22 lookups of 3 machine words. No dense 15051-by-15051 action matrix is needed. The incremental central pivot queue tests each newly independent pure row under the three actions. The final rank is rank(C), not the rank of a necessary-condition-only span.

## Independent checks actually performed

- AGENTS.md, STATUS.md, literature/failures overview, root #1, task #3, #96 and related #93 were fetched and reviewed.
- #93's latest head afc05a679facc943f224a23921c60b7a416f6ddb contains the compressed portable dual/frame files. The dual data were independently decompressed: 1,155,798 bytes, 30,896 lines, header crown-central-dual-v1 173 30721. The attempt to replay the full frame in the bounded JS environment timed out; no complete membership result or verified separator is claimed from that attempt.
- Independent Python reference tests (crown_square_split_test.py) ran locally: 2000 random block-triangular split-closure vs full-closure comparisons, and 260 symmetric-matrix action comparisons, all passed. These check the algorithm on test cases, not the real certificate.
- C++ compiler is available but this committed full C++ source was not compiled or run locally; GitHub DNS failed and Lean/Lake/Elan are unavailable. The new C++ self-tests and the real membership run are NOT RUN. The full repository tests, cache and verifier are NOT RUN. No Lean theorem is registered.

## Reproduction / first unresolved obligation

From the branch checkout, without -DNDEBUG:

    g++ -O3 -march=native -std=c++17 Lucchini/Research/crown_square_split.cpp -o /tmp/crown_split
    /tmp/crown_split --self-test
    /tmp/crown_split --split-self-test
    python3 Lucchini/Research/crown_square_split_test.py
    /tmp/crown_split --make-binary /tmp/crown_split_basis.txt
    /usr/bin/time -v /tmp/crown_split /tmp/crown_split_basis.txt 2>&1 | tee /tmp/crown_split.log

First goal: compile and run the new self-tests; then exhaust all 15 transfers, 21 representative mixed phases, and the pure central closure, recording exact ranks and terminal result. For a survivor, extract a separating linear functional from the final echelon form, and independently verify it annihilates the frame defects and all genuine forbidden rows (or compare to independently replayed #93). For a killed result, track provenance and replay the membership expression; investigate any disagreement with #93 using the actual markings and normalization. Neither a rank plateau nor a partial survivor is a solution. The reported #93 result is evidence from a separate PR, not a verified result of this branch. For Lean v4.36.0 and Mathlib v4.36.0 run the prescribed cache, tests and verifier and formalize the group/certificate bridge; no issue is closed.