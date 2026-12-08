# Portable replay input: exponent-120 counterexample candidate

These are generated mathematical data for
[PR #93](https://github.com/porarrirr/lucchini-20-49/pull/93).
`sample.dual.gz` contains the scalar separator and its generator images.
`frame.jsonl.gz` contains 30,548 genuine words whose fourth powers
span the discarded parity space. These are not proof binaries or
trusted inputs: the replay checks the condition on each word, its
parity rank, the whole normalized signature orbit, and the pair
criteria. It does not require the C++ search or PR #52.

Run from the repository root (do not use `python -O`):

    folder=research/certificates/crown-exp120-v1
    work=$(mktemp -d)
    gzip -dc "$folder/sample.dual.gz" > "$work/sample.dual"
    python3 Lucchini/Research/verify_crown_dual_extension.py "$work/sample.dual" --signature-orbit "$work/orbit-basis.txt"
    python3 Lucchini/Research/check_crown_dual_core.py "$work/sample.dual" "$folder/frame.jsonl.gz" "$work/orbit-basis.txt" --frame-file
    python3 Lucchini/Research/verify_crown_obstruction.py

Expected: 66-dimensional normalized signature orbit and
`COMPLETE NORMAL-CORE VERIFIED: 66 orbit maps; 239778 norm and 41481594 mixed checks`.
See [the paper proof and scope](../../strategies/crown-transfer-word-lift.md).
This is computational evidence and a paper-level argument, not
a Lean-verified result. Independent mathematical review remains required.

SHA256, compressed data:

    492e44a0b1f5a7af1af522a040f50927e743bd14473dda1c4a1118fa0059316b  sample.dual.gz
    9477810237f857df531c33626517def7ca28916a702c810ae19fefe27251458f  frame.jsonl.gz

## Smaller witness using the same frame

The file `core20-support.txt` selects 29 conjugates of the original
scalar dual, each normalized in the chosen parity basis. Summing
their signatures over F2 gives a new scalar dual; recomputing its full
normalized conjugacy span gives rank 20 instead of 66. The support is
a recipe, not a trusted orbit basis. The following rechecks the
quotient, parity action, good fourth power, forbidden frame, and
all forbidden lifts without relying on the rank-66 replay:

    folder=research/certificates/crown-exp120-v1
    work=$(mktemp -d)
    gzip -dc "$folder/sample.dual.gz" > "$work/sample.dual"
    python3 Lucchini/Research/verify_crown_dual_extension.py "$work/sample.dual" --combine-normalized "$folder/core20-support.txt" "$work/core20.dual"
    python3 Lucchini/Research/verify_crown_dual_extension.py "$work/core20.dual" --signature-orbit "$work/core20.orbit"
    python3 Lucchini/Research/check_crown_dual_core.py "$work/core20.dual" "$folder/frame.jsonl.gz" "$work/core20.orbit" --frame-file
    python3 Lucchini/Research/verify_crown_obstruction.py

Expected SHA256 of `core20.dual`:
`61e931bfb1eda3e320aef82617590fd724200fdb9c9302509e865d034d18c7227`.
Expected result: 30,548 independent genuine forbidden powers,
21 nonidentity forbidden conjugacy classes, 72,660 single-generator
norms, and 12,570,180 mixed tests. The extension has kernel of order
2^193 and total order 15·2^203. No minimality is claimed.

The normalization theorem and the reason these tests suffice are in
[the same proof](../../strategies/crown-transfer-word-lift.md).
Only the scalar dual has changed. This is not a Lean proof.

An optional [central quotient replay](../../strategies/crown-central-quotient.md)
shrinks the rank-20 candidate further while retaining the same marked
fourth power and forbidden identities.
