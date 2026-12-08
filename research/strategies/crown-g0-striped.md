# Shared-table replay of the compact G0 certificate

Refs #5, #149, #153–#158. This is the short-presentation and normalization
part of the compact counterexample route. The forbidden fourth powers
are a separate obligation; no unconditional result is asserted here.

The actual 64 cocycle entries are checked against the rank-one formula
`z · (a₁b₁ XOR a₂b₀)` with `z = 843055104`. A block is stored as three
all-or-none parity planes and one 35-bit center row. A product then uses
three packed ANDs against the shared direction and packed XORs.
`evalBlock_spec` checks the suffix-first orientation against left
wreath coordinates. Two crucial independent links are now explicit:

- Comparison labels for a relation are computed from the same 38
  coordinate columns used by the proposed base embedding. They are not
  a second table asserted by the generator.
- The negative labels must equal the inverses of the marked lifts. The
  signed check uses the inverse crown permutation and the local square
  correction, so a relation cannot silently use unrelated signed data.

The portable exporter proposes shift/mask programs for the affine
translation-byte permutations. Lean checks every output lane and range
for each used route; masks are also checked against their specified lane
selection. The programs are then only a cached implementation of the
ordinary wreath word evaluation. The normalizer check uses the same
data, including the rank-one skew correction, and retains the true
quotient key action. The ordinary Lean theorem
`G0CandidateKernel.kernel_eq_range` connects the resulting short-word
and conjugation checks to the actual kernel of the candidate generated
by the proposed base and the three marked lifts. No Schreier spanning
claim is needed for that candidate: it deliberately includes the
proposed base.

## Reproduce

Use Lean and Mathlib 4.36.0. Decompress the #153 artifact
`g0.bin.xz` to `g0.bin`. Its uncompressed SHA256 is
`bf0d42023eb791ec06a9905912354aeaeeca29de73c1956250546013bf48ce7e`.
Put the #153 checkout's `Lucchini/Research` on `PYTHONPATH` to make
`verify_crown_g0_export.py` visible. The Python emitter is not a proof
oracle; Lean checks generated equalities via the ordinary kernel.

    lake build +Lucchini.Research.G0SharedNormalizer +Lucchini.Research.G0SharedEndpoint
    export PYTHONPATH=/absolute/path/to/pr153/Lucchini/Research
    lake env python3 research/benchmarks/replay_g0_shared.py /absolute/path/to/g0.bin /tmp/g0-check --through sample
    lake env python3 research/benchmarks/replay_g0_shared.py /absolute/path/to/g0.bin /tmp/g0-full --jobs 3

`sample` builds the shared table and route program data, and verifies all
48 relation equalities, three inverse equalities, plane shape, fixed
direction, and all 114 normalization equalities for complement block
12. The optional `blocks` stop also checks the route audit and stops
before global proof assembly. The `kernel` mode produces
`G0KernelVerified.kernel`, `kernelFour`, and a conditional
`counterexample_of_bad` if every stage passes.

The early, independently packed arithmetic replay (before linking the
inputs) checked all 60 blocks and 48 words, or 737,280 vertex equalities,
in 439.37 seconds using two workers. The representative shared-table
relation shard (block 12) took 17.52 seconds on this runner; its
normalization shard took 9.46 seconds. A full shared-data
normalizer replay independently passed all 60 blocks (114 equations
per block, 1,751,040 vertex equations) against that same table and
basis. All 60 shared-data relation shards and the suffix-route audit
also passed; the generated G0CheckedAll module compiled, including
all 48 memberships for the actual signed lifts in the proposed base.
Generated sources and build
objects are reproducible from the immutable input and are not
committed on this branch.
