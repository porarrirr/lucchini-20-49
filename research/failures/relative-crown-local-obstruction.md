# Local abelian-kernel exclusion is false

Issue #3; related to `research/strategies/relative-crown-mod4.md`.

Let (P=W\rtimes U), where (W=M_2(\mathbb F_4)) and (U) is the upper unitriangular subgroup of (SL_2(4)), acting by left multiplication. Call the rank-two elements of W good, and all other elements of P bad.

The following proposed local implication is **false**: in every extension of P by an abelian kernel of exponent dividing 4, if every lift of every bad element has order dividing 4, then every lift of every good element has order dividing 4.

Reproduce the counterexample certificate with:

```sh
python3 Lucchini/Research/relative_crown.py
```

The stored edge-weight character defines a finite extension inside ((\mathbb Z/4)^P\rtimes P). The verifier checks all 844 bad norm-gradient conditions and finds 120 good canonical powers detected by the character. A rank-two matrix with columns (0,1),(1,0) has a lift of order 8. The proof converting the certificate to an extension is in the strategy note. The exact local solver also finds that all 180 good powers survive in the universal quotient:

```sh
python3 Lucchini/Research/relative_crown.py --solve-local
```

This refutes only the local implication, not Lucchini 20.49. In particular P is a 2-group. Passing from P to the full crown Q is essential.

## A failed shortcut for constructing a global extension

Consider affine functions on W in an induced mod-4 cochain model whose even kernel includes twice every Boolean quadratic polynomial on W. Suppose q is a bad affine transformation of order 4 with q squared equal to translation by u != 0. Choose an F2-linear form l with l(u)=1, and define m(x)=l(qx+x). Then under q the pair (l,m) changes to (l+m,m+1), a four-cycle on F2^2. The norm of the Boolean quadratic lm under the four powers of q is the constant function 1. Hence the norm of the kernel element 2lm is constant 2. Imposing that all bad lifts have fourth power zero therefore kills constant 2, including any good witness represented by this constant. This is a structural obstruction to this particular quadratic-function shortcut, not to arbitrary abelian kernels.

Exploratory attempts with coset projections and induced local modules also failed to produce a global witness. They are not exhaustive and are not evidence that the universal global quotient has no witness. The decisive unresolved computation is the global relative relation-module test, not another local-only exclusion.
