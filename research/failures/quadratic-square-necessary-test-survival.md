# Quadratic-square tests: completed results and open exact decision

Refs #3, #1, #18, #53, #54, #58, #67, #74. Mathematical research; exploration. No Lean declarations or graph changes.

## Completed exact arithmetic

Crown Q of order 15360, free marking encoded as (512,768,65), 46080 directed edges and 30721 free Schreier generators. All 15 order-four conjugacy representatives and Q-generator closures give binary relation rank 30548, quotient dimension 173. Quadratic square/commutator envelope dimension 15051. The target x² has support one in the resulting quotient basis.

The 315 forbidden involutions consist of 75 deficient translations and 240 involutions with nontrivial H-component. The affine-square test processed 682065 rows, rank 13131, and target SURVIVES. This rules out this necessary-condition-only shortcut; it is not a counterexample. With all ordered basis-pair mixed defects for the 15 order-four representatives (448935 candidate rows, including zeros), followed by the same affine-square rows, rank 13537 and target SURVIVES. Neither test includes all constant/single central corrections of order-four cosets.

Independent quotient verification: 92163 generator-equivariance checks on every original basis element, 15 forbidden constants and 2595 norm-basis checks passed. This checks that the computed quotient annihilates the entire binary relation span; the generation/elimination calculation supplies the reverse rank bound. Independent Python checks: 4096 associativity triples, all 307 affine subspaces of F2^4, mixed polynomial expansion, all 64 IA automorphisms of the rank-two free class-two exponent-four group. C++ word-collection bit operations checked against a coordinate-by-coordinate reference on 10000 seeded random pairs across dimensions 1,2,4,63,64,65,127,128,129,173. All passed.

The generated binary echelon text file had SHA256 051a422b6f1e99a389476c641d7c8010b322d3e6c5dff5ab3f3cc6dca89ba7f4 with the deterministic marking/order above.

## Incomplete augmented computation

The direct word evaluation and augmented elimination avoid the unknown central cocycle by retaining original Schreier parity coordinates. Two modes are provided. The subset mode closes only binary-independent raw rows; the exact mode closes every augmented-independent raw row and then imposes constant/single/pair words. Both were run on the full Q. The subset mode reached full binary rank 30548 by the ninth order-four representative q=289, with central rank 14392 after 161088 rows and a surviving target. The subset mode subsequently completed q=290 (tenth representative): 168769 rows, binary rank 30548, central rank 14393, target SURVIVES. Exact mode completed the first representative q=257 with 136087 rows, binary rank 28744, central rank 13953, target SURVIVES. Both processes were stopped during subsequent representatives; neither result may be used to assert existence of an extension. Intermediate ranks are recorded in the PR, not a full decision. Parallel PR #93 independently found a restricted-set survivor (181-dimensional parity quotient and central rank 8555); our 173-dimensional quotient and larger row set complement that work. No global central membership certificate yet.

## Reproduction

From repository root, GCC 14.2.0 (C++17), Python 3.13.5:

    g++ -O3 -march=native -std=c++17 Lucchini/Research/crown_square_binary.cpp -o /tmp/crown_square_binary
    /tmp/crown_square_binary /tmp/crown_square_binary_basis.txt
    g++ -O3 -march=native -std=c++17 Lucchini/Research/crown_square_quadratic.cpp -o /tmp/crown_square_quadratic
    /tmp/crown_square_quadratic /tmp/crown_square_binary_basis.txt --verify-module
    /tmp/crown_square_quadratic /tmp/crown_square_binary_basis.txt
    /tmp/crown_square_quadratic /tmp/crown_square_binary_basis.txt --mixed
    python3 Lucchini/Research/crown_square_quadratic_check.py
    g++ -O3 -march=native -std=c++17 Lucchini/Research/crown_square_augmented.cpp -o /tmp/crown_square_augmented
    /tmp/crown_square_augmented --self-test
    /tmp/crown_square_augmented /tmp/crown_square_binary_basis.txt --subset
    /tmp/crown_square_augmented /tmp/crown_square_binary_basis.txt

The source combines locally executed modes, removes an unused helper, and makes output paths configurable; the consolidated versions need a fresh independent run. Do not compile with NDEBUG because the checks use assertions. The last command is the exact finite decision; only COMPLETE SURVIVES (or KILLED) is conclusive, after mathematical review. For a killing calculation, extract and independently check a provenance certificate. If it survives, verify the crown criterion and construct the quotient certificate before claiming refutation. If exponent 120 is ruled out, exponent 240 and larger-kernel branches remain (see #67/#74).

No GAP library enumeration. Lean, Lake, Elan and GAP were not installed; git ls-remote failed with Could not resolve host: github.com. Repository cache, Python repository tests and verify.py not run. Next after the computation: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py; independent #5 review. No Target/Result/graph/STATUS/route changes.
