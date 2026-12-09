# Binding the rank-20 binary data to the concrete crown in Lean

Refs #3, #5, #93, #126, #130, #137, #143 and the independent exact
replay in #148. This branch integrates the proposed Lean modules of
#126, #130 and #143 as prerequisites; it makes no change to the target
or to the review/verification rules.

## New checked connections

- `LabelledCayleyReplay.eval_left` and `labelsAlongKey_spec`: the
  signed walk reads a negative edge's label at the predecessor and
  inverts it. The label product equals the wreath coordinate at
  any starting vertex. Signed successors suffice; the encoding need
  not be onto its code space.
- `CrownF4.mulKey_spec`, `stepKey_spec` and `badKey_spec`: the
  two-byte key multiplication uses the actual F₄ structure constants
  and the same column/row orders as the portable input. The signed
  letters use the actual marks and inverses. The Boolean BAD test is
  exactly fourth-power identity and not a full-rank translation.
- `BinaryCrownLabels.crown_wordBits_spec`: under the explicit
  strict-lower bounds, the packed binary cocycle word evaluator is
  the actual wreath coordinate. There is no assumption on where the
  packed label data came from.
- `CrownCore20Interface.notKourovka_of_core20_coordinates`: for the
  candidate using this diagonal, it suffices to check two table cells
  and all the BAD fourth-power coordinates. The crown exponent,
  inability to generate the crown with two elements, and the
  exponent-preserving subgroup obstruction are already linked.

## Reproduce on the real rank-20 certificate

First run the portable replay in #137 and keep its output
`core20.dual` and input `frame.jsonl.gz`. Let `replay` be that
checkout and `dual` and `frame` be the full file paths.

    lake build +Lucchini.Research.CrownCore20Interface
    PYTHONPATH="$replay/Lucchini/Research" python3 research/benchmarks/gen_crown_core20_labels.py "$dual" --frame "$frame" > /tmp/CrownCore20Sample.lean
    lake env lean /tmp/CrownCore20Sample.lean

The generator emits the complete label table, not only the entries
used by the example. Lean checks the actual positive witness of
order eight and one signed frame word at the identity coordinate.
The frame sample exercises inverse letters and is checked to land
over a BAD element of the crown. The generated module uses
`decide +kernel`, not a trusted external checker. It is not built
during ordinary CI so that the expensive table elaboration is opt-in.
The full generated source plus witness and signed sample took 69.539 s
wall time and 6,301,576 KiB peak child RSS on Lean 4.36.0.

This is not a complete refutation. The remaining obligation is
`core20-forbidden-label-coordinates`: prove the checked frame generates
the discarded part, verify the normalized signature span controls
all coordinates, check coverage of BAD conjugacy classes, and
complete the single and mixed norm checks. One frame sample only
tests the words-to-labels binding; it supplies no coverage claim.
