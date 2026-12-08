# A uniform involution-lift obstruction via SL2(2)

Mathematical research, exploration, refs #3, #1, #56, #18–#20, #54.
Graph node target; no selected route or formal dependency. The numerical
certificates here are checked by a short independent verifier, not by Lean.
The proof below is a paper candidate pending independent review.

## 1. Exact claim (all finite fields of characteristic two)

Let D=F_(2^f), f>=1, V=D^2, W=V^2, H=SL2(D), and Q=W semidirect H.
Call a 2-element of Q GOOD if it belongs to W and its two columns are
D-independent; all other 2-elements are BAD. Suppose pi:G->Q is a finite
extension with abelian 2-group kernel K of exponent 2^k, k>=2. Assume
some GOOD lift has order 2^(k+1) and every lift of every BAD 2-element has
order dividing 2^k. (All lifts of a 2-element are 2-elements.)

**Then every lift of every nonidentity involution of the embedded H has
order exactly 2^k.** The same holds for its Q-conjugates. In particular
the extension cannot split over even one such cyclic subgroup, or over
any standard SL2(2) subgroup. This is uniform in f, including odd prime
degrees left by #56. It does NOT exclude all nonsplit abelian kernels.

## 2. Compression and restriction to F2

Let N=K[2^(k-2)], the subgroup of elements killed by 2^(k-2).
It is characteristic in K and normal in G. If y maps to an element
of order 2^d and has order 2^c, the cyclic group <y> intersects K in
a cyclic group of order 2^(c-d), and intersects N in a subgroup of
order 2^min(c-d,k-2). Thus the image of y in G/N has order
2^max(d,c-k+2). In Q all 2-elements have order <=4:
in H all 2-elements have order <=2 by the two-dimensional unipotent
matrix form; the square in Q belongs to elementary abelian W.
Therefore every BAD lift in G/N has order <=4, the kernel has exponent
dividing 4, and the GOOD witness has order 8. This is the compression
from #56, recalled with its hypotheses.

All nontrivial involutions of SL2(D) are conjugate (nonidentity
unipotents have a single Jordan block, and the determinant of a
GL2(D) conjugator can be normalized by a scalar since squaring is a
bijection on D*). Fix any such involution and conjugate it to the
standard b=[[1,1],[0,1]]. Conjugate the witness along with it.
The GL2(D) coordinate changes on the two copies of V commute with
H and send any GOOD witness image to z0=(e1,e2), while preserving b
and BAD. Now restrict to the inverse image of

    Q0 = (F2^2)^2 semidirect SL2(2) <= Q.

Every BAD element of Q0 is BAD in Q, since dependent columns over
F2 stay dependent over D. The witness remains above z0. It remains
to show that the exponent-four kernel extension of Q0 cannot have
an involution above b.

## 3. An involution lift implies a section on SL2(2)

Write E for the preimage of the embedded SL2(2)=S3, K for the
compressed abelian kernel, C3 for the normal subgroup of S3, and
D0 for a complement to K in the preimage of C3 (Schur–Zassenhaus).
All such complements are conjugate there; since K is abelian and
the preimage is K D0, they are K-conjugate. Thus E=K N_E(D0) and
the normalizer maps onto S3. Moreover K intersect N_E(D0)=C_K(D0):
if k normalizes D0 then conjugation fixes its image in C3, and the
map on D0 is injective. Set K0=C_K(D0).

Assume x above b has order two. Write x=k n with n in the normalizer
above b, so n^2 belongs to K0. In additive K the equality x^2=1 is

    (1+b)k + n^2 = 0.

The action of S3 on K is well-defined because K is abelian. Let c
generate C3; the coprime averaging operator e=(1+c+c^2)/3 on K is
well-defined (3 is invertible modulo exp K) and is a projection
onto K0. Since b normalizes C3, e commutes with b. Applying e gives
(1+b)e(k)+n^2=0. Consequently n'=e(k)n is an involution above b
normalizing D0. It inverts D0 because its quotient action does.
The subgroup <D0,n'> is isomorphic to S3, maps isomorphically
onto the embedded SL2(2), and supplies a section. No splitting over
W or over the whole Q was assumed.

## 4. A 64-relator certificate excluding a section over S3

Here Q0 has order 96. In H0=SL2(2) choose
a=[[0,1],[1,1]], b=[[1,1],[0,1]]. The group F=H0 * <z> maps
onto Q0 with z mapping to z0. Indeed the orbit of z0 under H0
spans the four-dimensional F2-space W0; the script checks generation
of all 96 elements by a,b,z. Let R be the kernel. If a section over
H0 exists in the proposed extension, send the factor H0 to the
section and z to the chosen order-eight lift. Then R maps into
abelian K of exponent dividing 4. All BAD fourth powers have
trivial image. Hence it suffices to show z^4 is in the Z/4-span of
BAD fourth powers and their conjugates in R_ab/4R_ab.

An explicit model of this module is the cycle space over Z/4 of
the graph Y with vertices W0 and one directed z-edge for each
g=(w,h) in Q0, from w to w+h z0. This follows from the cover of
the presentation complex of H0 * <z> belonging to R: its vertices
are Q0, and each connected component of the H0-labelled subcomplex
is a Cayley presentation complex of H0, hence simply connected.
Collapse these components; no additional two-cells on z remain.
Equivalently use the Schreier graph and impose all translated
relations of H0. The graph has 16 vertices, 96 edges and cycle rank
81. The cycle module embeds in the free Z/4 edge module (no
two-cells). This gives an especially simple direct certificate.

For a positive word w(a,b,z) with BAD image, w^4 is a closed loop.
For any starting g in Q0 the corresponding edge-chain of w^4
is the class of a conjugate (use a path from identity to g;
the forward and inverse paths cancel in edge chains).
A letter a or b contributes zero after collapsing H0-edges;
a letter z at g contributes 1 to edge g. The certificate in
Lucchini/Research/s3_selective_certificate.py lists 64 triples
(word, starting g, coefficient mod 4). Every word has BAD image,
every fourth power closes, and the weighted sum of the 96 edge
coordinates is **exactly** the edge-chain of z^4, modulo 4.
This is checked directly without modular elimination, averaging,
or reliance on the discovery algorithm. Consequently every such
extension split over H0 kills the good fourth power, a contradiction.

Together with Section 3 this excludes all order-two lifts of b
after compression. Since every lift in the compressed group has
order <=4, each has order 4. For the original lift y of b,
d=1 and max(1,c-k+2)=2, so c=k exactly. This proves Section 1.

## 5. Negative control: nonsplit F2 restriction alone cannot work

Do not infer an exclusion merely by restricting to Q0 and dropping
the section assumption. In the full free cover F'=free(a,b,z),
R'=ker(F'->Q0), the graph has 96 vertices and 288 directed edges.
The script supplies a 288-entry Z/4 edge cochain, giving value 2
on z^4. For each nontrivial BAD cyclic subgroup C (39 in total),
form the quotient graph by left C-orbits. If m=|C|, the weighted
transfer cochain on each orbit edge is (4/m) times the sum of the
original edge labels. The script checks that it is a coboundary
by constructing vertex potentials and checking every orbit edge
(4320 in total).

For any word f with BAD image generating C, the closed path of f
in the orbit graph transfers to the path of f^m in the full graph;
multiplication by 4/m gives f^4. The coboundary evaluation is zero.
Identity-image fourth powers are zero modulo 4. Thus the cochain
annihilates every BAD fourth power (including all conjugates, since
BAD is conjugacy-invariant) and kills [R',R'] and (R')^4. It detects
z^4. Consequently the universal free quotient killing those
relations is a finite extension of Q0 by an abelian exponent-four
kernel, satisfying the selective-power conditions, with an
order-eight lift. Finiteness follows because R' is finitely
generated (rank 193 by Schreier). This is a counterexample to the
unrestricted F2-local exclusion, NOT to 20.49. The group Q0 is
soluble and the restriction alone lacks the critical crown
generation hypothesis. In particular an argument using solely
the F2 restriction must retain information about the involution
lifting or extra H action. This negative control is verified
without using the split certificate or assuming the cochain
detects a Q-invariant character.

## 6. Verification and next obligation

Python 3.13.5, no external dependencies. Ran the exact submitted
script; outputs:

    split certificate: 64 BAD translated fourth powers; all 96 coordinates agree
    free-cover character: 39 BAD cyclic subgroups; 4320 orbit edges; target value 2 mod 4

This is a finite exact certificate check, not a GAP library search.
Discovery used explicit word enumeration through length four and
mod-4 row elimination for the split certificate, and cyclic-orbit
transfer and odd averaging for the free cochain. The direct
verifier does not need either discovery algorithm.

Lean/Lake/Elan/GAP absent; git ls-remote failed DNS (Could not
resolve host: github.com). Repository cache, tests and verify.py
not run. No Lean declaration or linked graph edge. Target, Result,
graph, STATUS, toolchain and selected route unchanged. Independent
review required. First remaining goal: show an involution of H
has a lift of order <2^k (or exclude the class of extensions
where all such lifts have maximal BAD order). In cohomological
terms the compressed class in H^2(H,K) must restrict nontrivially
to every nontrivial involution subgroup. This is a necessary
condition, not a sufficiency claim. For the odd prime-degree case
one can use it to screen module extensions before the much
larger global relation-lattice computation.

Next from a configured checkout:

    python3 Lucchini/Research/s3_selective_certificate.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

For formalization, start with the finite edge-chain equality and
coprime averaging projection; the cover-to-relation-module bridge
is still unformalized. No issue closed.
