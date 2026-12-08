# A smaller exponent-120 candidate via a central quotient

Refs #3 and #5. This is an exact computational refinement of the
[rank-20 normal-core replay](../certificates/crown-exp120-v1/README.md),
not an independently reviewed or Lean-verified endpoint.

Let `G → Q` be that replay's candidate and let `K` be its kernel. Its
173 binary parity coordinates and 20 central label coordinates
separate kernel elements by the normalized-orbit rank argument. In
particular, on elements with parity zero the stored labels are additive.
The computed commutator coordinate vectors have rank 20, so each
coordinate unit of the central label space is represented by a product
of commutators in the retained generators.

In the parity space the common polar radical has dimension 66. On
the radical, squaring in the central labels is linear: the
cross term in the square of a product is its commutator and vanishes.
The square map has rank 1 there, leaving 65 dimensions of parity
with central lifts of order dividing two. Lifting a basis using the
ordered retained generators, and adjoining the 20 central units,
gives a basis of the elementary abelian group Ω₁(Z(K)) of dimension 85.
The lifted vectors commute and have order dividing two, so their
coordinates in this basis are linear, even though the original label
group law is bilinear-twisted.

The check evaluates conjugates of the same retained words at all 20
label coordinates. For a radical basis vector it matches the
conjugated parity against the chosen radical basis and subtracts the
label value of that product; for a central unit it applies the
same conjugation to its commutator expression. This derives the
three linear actions directly from the words. Their simultaneous fixed
space has dimension 24 and contains the nonzero marked fourth power.
Taking a 23-dimensional complement to this power in the fixed space
gives a subgroup `D ≤ Z(G) ∩ K`. The script tests independence,
pointwise invariance under all three marks, and non-membership of the
marked fourth power in `D`.

Consequently `G/D` projects onto the same `Q`. Its kernel still
has exponent dividing 4, every forbidden fourth power still vanishes,
and the distinguished element still has a nontrivial fourth power
and eighth power 1. The same crown-side argument applies: `G/D` is
a candidate of exponent 120 with no matching 2-generated subgroup.
Its order is `15 · 2^180`; no minimality is claimed. This is only a
smaller quotient, not a substitute for checking the original certificate.

After the rank-20 replay has passed, retaining the same temporary
directory used for its dual and orbit files, run:

    python3 Lucchini/Research/check_crown_central_quotient.py "$work/core20.dual" "$work/core20.orbit"

Expected: radical dimension 66, zero-square radical dimension 65,
elementary centre dimension 85 and
`PASS central quotient: fixed dimension 24, removed rank 23, marked fourth power survives`.
