# Lean model for the compact G0 array certificate

Refs #149, #151, #152, #153 and #5. This branch does not alter the
fixed problem, endpoint, toolchain, verifier, or active route.

- The normalized 8-by-8 binary cocycle table constructs a genuine
  class-two group of exponent dividing four. The kernel checks
  512 identities on the parity space without enumerating (2^{35})
  center elements. Packed multiplication and inverse are linked to
  the actual group operations.
- The left-walk array coordinates used by the C++ extraction are
  transported to the existing right-translation wreath product by
  (F_{m right}(v)=F_{m left}(q^{-1}v^{-1})). A checked theorem
  proves exactly the C++ multiplication order, including for
  noncommuting vertex labels.
- In the ((2,3,5)) proof, 13 rewriting equations are derived in
  an arbitrary group from the three relations, and 120 transitions
  certify a covering set of 60 positive normal forms. The proof
  does not assume a classification or a correct completion search.
  With eight commuting translation involutions and their sixteen
  conjugation relations, the crown presentation gives at most
  (60cdot256) elements. A surjection of that quotient onto the
  15,360-element crown identifies the kernel if the relators are
  verified to lie in the proposed subgroup.

Reproduce the concrete local group and order-eight mark using the
packed data from #153:

    lake build +Lucchini.Research.CrownF4PackedWalk +Lucchini.Research.CrownG0Packing +Lucchini.Research.WreathLeftCoordinate
    xz -dc /path/to/g0.bin.xz > /tmp/crown-g0.bin
    python3 research/benchmarks/gen_g0_lean_witness.py /tmp/crown-g0.bin > /tmp/ConcreteG0Witness.lean
    lake env lean /tmp/ConcreteG0Witness.lean

With the exact artifact (uncompressed SHA256
`bf0d42023eb791ec06a9905912354aeaeeca29de73c1956250546013bf48ce7e`),
the optional concrete benchmark took 8.717 s and 3,104,172 KiB peak
child RSS. It proves the exported mark's order is eight; the generated
module is not imported by the default build. This is not yet a Lean
refutation: remaining work is to connect the full basis
homomorphisms, normalizer and 48 relator memberships, and the
complete BAD fourth-power checks to these interfaces.
