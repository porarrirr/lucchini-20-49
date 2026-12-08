# Checking mixed norm blocks in the Lean kernel

For a fixed forbidden representative and one conjugate of the scalar
dual, each row consists of the suffix masks
`(u₁ XOR u₂ XOR u₃, u₂ XOR u₃, u₃)`. The three column tables are
transposed polar covectors of the complementary factors. Over F2,
one three-term packed row check implies all six ordered mixed terms
sum to zero in each output coordinate. This is
`Lucchini.PackedBinaryRows.fourfold_mixed_of_check`; the executable
`checkRows` and its concatenation theorem only import `Init`.
The implication does not assert that any supplied table has the
correct group-theoretic provenance.

With [the rank-20 replay](https://github.com/porarrirr/lucchini-20-49/pull/137)
checked out separately and its `core20.dual` regenerated:

    lake build +Lucchini.Research.PackedBinaryExec
    PYTHONPATH="$replay/Lucchini/Research" python3 research/benchmarks/gen_crown_packed_block.py "$dual" 3072 > /tmp/CrownMixedBlock.lean
    lake env lean /tmp/CrownMixedBlock.lean

For forbidden representative 3840 and conjugate 3072, this computes
one full 173-by-173 block from the portable dual, splits its 173 rows
into kernel calls on at most eight rows each, and combines them with
`checkRows_append`. On Lean 4.36.0 the benchmark passed in 44.867 s
wall time with peak child RSS 847,952 KiB. A deliberately nonzero
product is also rejected. No compiled decision oracle is used. The
command is a representative benchmark, not a replay of all blocks.

Next obligation: in Lean, derive the masks from the actual words and
bilinear cocycle, and bind the representative checks to the full
kernel. Reducing the mixed computation modulo the common polar
radical may further cut the number of rows before bulk replay.
