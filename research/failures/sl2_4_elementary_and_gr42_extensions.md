# SL2(4) extension observations imported from the progress patch

Affected issue #1, node target; unverified source reports, not independent computational evidence.

* Split crown powers embed in direct powers of L and contain a diagonal L with the same exponent, so t>=2 does not give a minimal-exponent group.
* The elementary-abelian 2-kernel strict-gap obstruction is explained in the accompanying strategy note. It does not prove the unrestricted converse.
* In a regular finite p-group the elements of order dividing p^k form a subgroup. If the coordinate preimages generate P and all have exponent at most p^k, P itself has exponent at most p^k.
* The source reports degree-2 tensor-ideal dimension 34/64, degree-4 dimension 3967/4096, and 3969/4096 after adding separate homogeneous fourth-power terms, with the target tensor then in the span. These figures are not independently verified. Separating homogeneous terms may impose stronger relations than the actual group relation.
* The source reports a Heisenberg construction over Z/4[phi]/(phi^2-phi-1), with the diagonal coordinate preimage containing order-8 elements (192 of 256 tested). No script was supplied; do not use this as certified evidence.
* The source reports GAP 4.12.1 local Sylow survival: SmallGroup(32,7), a C2 x C2 action with extension order 128, and a p-quotient of order 1024 of the free group on x,h1,h2 with relators h1^2,h2^2,[h1,h2],(xh1)^4,(xh2)^4,(xh1h2)^4,x*x^h1*x^h2*x^(h1h2), computed with EpimorphismPGroup(Gfp,2,4). It reports order(x)=8 and all elements outside the kernel having order dividing 4. This is an unreproduced local report, not a global counterexample. The action and exact commands need reconstruction before elevating its status.

No GAP or Python experiment from the original patch was run here. Do not mark these reports as verified or close any issue.
