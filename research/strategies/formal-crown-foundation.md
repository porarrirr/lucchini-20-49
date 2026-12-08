# Lean foundation for the selective crown certificate

Refs #1, #3, #5, #93. Primary role: formalization, exploration.
This change proves generic statements, not the counterexample itself.
The target is unchanged and the certificate is not imported as an axiom.

* `BilinearCentralGroup` implements the finite central coordinate
  group with a bilinear cocycle. It proves that zero base coordinates
  commute with everything, the commutator has zero base coordinate,
  and exponent divides four when both coordinate groups have exponent
  dividing two.
* `LabelledWreath` implements the right-translation action used by
  the Cayley edge labels, proves product/inverse/power evaluation,
  finiteness, the projection range of the labelled extension, and
  control of powers in its kernel.
* `CayleyKernelGenerators` proves the kernel generation identity by
  telescoping chosen lifts across any product. No Reidemeister–
  Schreier freeness result is needed for this construction.
  It also proves the abstract exponent-120 criterion and the final
  implication into the negation of the fixed Lucchini proposition.

The next obligation is to connect the concrete portable certificate in
#93 to these generic definitions: finite F4 crown facts and exponent 60,
then a kernel-checked binary module/orbit/frame checker, and then the
forbidden-pair calculations in the labelled wreath. Compare the matrix
criterion sum_(i<j) U_i^T B U_j=0, which represents the mixed tests
without expanding all group words. The paper-level crown obstruction and
the portable Python replay remain separate evidence. No Result or
active-route changes and no issue closure.
