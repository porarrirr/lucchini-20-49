# Fast certificate for the G0 coordinate homomorphisms

Refs #5, #149, #153 and #154. The direct checker interprets the eight
parity representatives and each binary center column, proving that a
successful check gives a group homomorphism on the entire 38-bit kernel.
For this particular payload there is a faster description:

1. At each vertex the three parity basis images have low bits
   1, 2 and 4 in order. The remaining three high parts give a linear
   central shift (s) of the binary parity.
2. The cocycle has only values 0 and (z=843055104). If a linear
   center map (c) fixes (z), then ((v,t)mapsto(v,c(t)+s(v)))
   respects the group law. Lean proves this directly from the cocycle
   formula; no automorphism or full lookup is assumed.
3. The only columns involved in (c(z)) are 22, 25, 28, 29 (zero
   based among the 35 center columns). Pack each consecutive block of
   256 vertices into four natural numbers, 35 bits per slot.
   A checked XOR of the four words imposes the fixed direction in
   every slot. The theorem is insensitive to the other center
   columns and to the central shifts. Families of such homomorphisms
   combine into the wreath base, injectively if the identity
   coordinate is identity.

## Replay with actual data

Using the artifact from #153, decompress it as in its README:

    lake build +Lucchini.Research.G0FixedDirection
    python3 research/benchmarks/gen_g0_fixed_direction.py /tmp/crown-g0.bin > /tmp/ActualG0FixedDirection.lean
    lake env lean /tmp/ActualG0FixedDirection.lean

All 60 block equations (15,360 vertices), the cocycle table and the
single-direction property pass Lean's kernel in 5.378 s with peak
2,715,332 KiB. As an independent same-semantics check,
`gen_g0_coordinate_checks.py /tmp/crown-g0.bin --start 3000 --count 16`
emits 16 complete coordinate homomorphisms from 64 checks each;
those also passed (17.055 s, 2,631,656 KiB). The generated source is
opt-in. The blocks prove the central fixed-direction obligations on
the generated four columns; they do not prove lift normalization,
relator membership, or forbidden fourth-power identities.

Next: assemble all of the vertex basis data, and verify the three
marked lifts normalize the embedded subgroup and the 48 presentation
relators lie in it. The packed XOR technique can also check entire
central rows for those relations.
