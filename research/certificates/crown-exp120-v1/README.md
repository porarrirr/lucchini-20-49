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
