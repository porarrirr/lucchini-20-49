# Portable array export for the order-(15cdot2^{48}) candidate of PR #149

Refs #3, #5, #149 and #152. This is an independently executed finite
replay of the group constructed from the exact closed relation space.
It is not an end-to-end Lean proof. The standalone writer does not change the elimination procedure.
The pinned original closure was also run with an independent exporter,
saved here as a patch. The updated #149 branch has its own exporter,
which was not used to generate the checked payload.

## Direct replay (without recomputing elimination)

    xz -dc research/certificates/crown-g0-v1/g0.bin.xz > /tmp/crown-g0.bin
    python3 Lucchini/Research/verify_crown_g0_export.py /tmp/crown-g0.bin

The independent Python verifier uses an explicitly reconstructed F4
and crown group, generic wreath multiplication/inversion, and the
exported values alone. It checks:

- the (8^3) cocycle identities and the ordered normal form;
- the basis homomorphisms at all 15,360 vertices, with injectivity of
  the product map certified by the identity component;
- normalization by all three marks and all 48 quotient relators;
- all 46,080 marked Schreier root labels span the 37-dimensional
  elementary quotient of the explicit rank-38 kernel (Frattini rank
  one), using the presentation argument in #152 for containment;
- the complete BAD conjugacy partition, and for all 21
  nonidentity representatives both the base fourth power and all 38
  single-generator products and nine ordered pairs of noncentral
  generators. For the 35 central directions this tests the fourth
  powers directly in the wreath product, not an inferred norm action;
- the order-eight lift.

Thus the root Schreier test is not the original sample of 200. Once
kernel containment follows from the presentation, spanning modulo the
Frattini subgroup proves that the marked subgroup itself has full
kernel. The usual class-two norm argument then covers all kernel
elements as in #152. A deliberately altered cocycle was rejected by
the normalization check. Checking the concrete group and universal
implication in Lean is a separate obligation.

## Rebuild the export from source

The C++ extraction's intermediate format uses native integer layout;
the following commands were checked with GCC 12.2 on x86-64 Linux.
The portable final export consists of the literal 8 bytes `CROWN38\0`
followed by little-endian 64-bit unsigned integers: dimensions
`(15360,3,35)`, 60 sparse complement bytes, three dense marks in the
order `(512,768,65)`, 64 row-major cocycle entries, three 15,360-entry
mark arrays, and 38 15,360-entry basis arrays. A packet's low three
bits are its parity, remaining bits its center. Vertex order is dense
complement index followed by the translation byte; the sparse
complement bytes permit independent conversion.

    work=$(mktemp -d)
    git fetch origin refs/pull/96/head
    git show be74fb58d2138b2102651ee06314a8bf9e441bda:Lucchini/Research/crown_square_binary.cpp > "$work/binary.cpp"
    g++ -O3 -std=c++17 "$work/binary.cpp" -o "$work/binary"
    "$work/binary" "$work/basis.txt"
    git fetch origin refs/pull/149/head
    git show d1e1b2236953ba56bcb8c7dc902547bab2215854:Lucchini/Research/crown_square_augmented_exact.cpp > "$work/exact.cpp"
    patch "$work/exact.cpp" < research/certificates/crown-g0-v1/independent-quotient-export.patch
    g++ -O3 -std=c++17 -fopenmp "$work/exact.cpp" -o "$work/exact"
    "$work/exact" --self-test
    OMP_NUM_THREADS=7 "$work/exact" "$work/basis.txt" "$work/quotient.bin"
    g++ -O3 -std=c++17 Lucchini/Research/crown_counterexample_g0.cpp -o "$work/extract"
    "$work/extract" "$work/basis.txt" "$work/quotient.bin" "$work/g0.bin"
    python3 Lucchini/Research/verify_crown_g0_export.py "$work/g0.bin"

The exact run took 408.091 s and matched #149: 30,548 parity pivots,
14,430 central pivots, 882,627 processed rows, final central
dimension 621, marked target survives. The intermediate writer
composes the first quotient projection with elimination in its
remaining coordinates; the two skipped legacy action fields are zero
and were not used as data.

SHA256:
```
051a422b6f1e99a389476c641d7c8010b322d3e6c5dff5ab3f3cc6dca89ba7f4  basis.txt
001e66141059cc4067498204a3d299aa6a3703815620040e461fe01b0640dacf  quotient.bin
bf0d42023eb791ec06a9905912354aeaeeca29de73c1956250546013bf48ce7e  g0.bin
0de63a0c0d369642f144ea181dc028410fd2bee8329ed4785f074ba05faae97a  g0.bin.xz
```
