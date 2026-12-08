# Independent power-relation certificates (Agent 03)

Refs #1, #3, #5, #74, #96, #93, #123–125, #128. Graph node `target`.
Primary role: integration and verification. Exploration, no selected route.
This is a separate checker, not a solver, and accepts neither a search rank
nor a survivor of a restricted row set as a final certificate.

## Original group and membership certificates

Use the free three-generator cover F -> Q, Q = (F4^2)^2 ⋊ SL2(4),
and R its kernel. The checker reconstructs the right Cayley graph and
its positive-edge breadth-first spanning tree. For each non-tree edge
it constructs the actual based Schreier generator. A signed free word
is walked in Q, with signed non-tree edges collected in traversal order.
The marking is #96's (order-three, order-five, translation); the
generator encodings are 512,768,65 in that enumeration. There are 30,721
Schreier generators and 3,916 forbidden 2-elements including identity.
No search-generated compression matrix is an input.

Let L=R/gamma_3(R), S={f^4 in L: f in F, rho(f) forbidden}.
The set S is F-conjugation-invariant, including all fourth powers of L.
Let D1=<S>, D2=<s^2:s in S>, and t=x^4 for the marked good lift.
These are F-normal subgroups.

* Mode 120: check an ordered product of genuine fourth powers (powers
  0..3 of each factor) against t in the original relatively free
  class-two exponent-four group. Normal coordinates (a,b) use
  a_i modulo 4, b_ij modulo 2, with collection
  b_ij(uv)=b_ij(u)+b_ij(v)+a_j(u)a_i(v), i<j.
  This is exactly the free class-two exponent-four group: the displayed
  model has exponent four and independent basis coordinates; conversely
  collection gives the normal forms since fourth powers are killed and
  commutators have order dividing two. Equality is sufficient for
  t in D1 since all fourth powers of R already belong to D1.
  Inverses of original factors can be encoded by coefficient 3 or by
  inverting the base word. Conjugates can be encoded by conjugating the
  base word itself. No arbitrary vector asserted to be a relation is
  accepted.

* Mode 240: accept a coefficient vector over Z/4 for the original
  doubled logs of genuine fourth powers. In the free class-two
  exponent-eight group use (a mod 8, b mod 4), with the same collection.
  Define lambda=(a, (2b_ij-a_i a_j)_ij) modulo 8. This coordinate map
  is injective, obeys lambda(u^k)=k lambda(u), and has multiplication
  correction W(a,a')_ij=a_j a'_i-a_i a'_j. The code evaluates this log
  modulo 4 directly on signed Schreier words. Suppose
  lambda(t)=sum c_i lambda(s_i) modulo 4. Then in the exponent-eight
  group the product u=prod (s_i^2)^c_i has log
  2 sum c_i lambda(s_i)+4 sum_(i<j) c_i c_j W(a_i,a_j).
  The commutator [s_i^2,s_j]=s_i^2 s_j s_i^-2 s_j^-1 has log
  (0,4 W(a_i,a_j)). Hence the original relator derivation is
      t^2 = u prod_(i<j) [s_i^2,s_j]^(-c_i c_j).
  Each correcting commutator is in D2 by F-normality, and each may
  be expanded as a product of genuine forbidden eighth powers and
  their inverses. Since the identity fiber supplies all eighth powers,
  equality in the free exponent-eight quotient suffices in L/D2.
  This proof supplies the missing lift from an additive certificate,
  without trusting #74's general even-power lemma.

For exponent 120 a compressed positive certificate may be lifted as
follows. If P:A=R/Phi(R) -> U is the parity quotient and the kernel has
a basis d_i represented by products r_i of genuine forbidden powers,
the kernel of Gamma(A)->Gamma(U) on the central layer is spanned by
the squares of r_i and commutators [r_i,y] with parity basis lifts y.
Indeed choose a basis of A extending d_i and use the square and
commutator basis in that marking. These correcting elements are in D1.
Each can be expanded into actual forbidden factors and checked by the
uncompressed mode-120 verifier. A compressed equality alone, without
these corrections or an independently verified kernel theorem, is
not accepted.

## Negative certificates without trusting a compressed quotient

A certificate supplies a bilinear matrix B and explicit labels for
EVERY original Schreier generator. The auxiliary group K has elements
(a,z), a in (Z/M)^d, z in Z/M, and multiplication
(a,z)(b,w)=(a+b,z+w+B(a,b)). The inverse is (-a,-z+B(a,a)).
Bilinearity proves associativity directly. Thus each choice of labels
defines an actual homomorphism on R by freeness, without an
equivariance or compression assumption. The verifier computes all
closed words in that map using the original signed paths.

* For 120, M=2 and B is arbitrary. K has exponent dividing four.
  Require every forbidden fourth power to map to identity and t to
  have nonidentity image. The map kills D1 and separates t. The map
  need NOT be F-equivariant: D1 is already F-normal because the
  verifier checks all forbidden f, not only chosen representatives.
  This also addresses the non-normality of the individual separator
  reported in #93.

* For 240, M=4 and B must be alternating (zero diagonal and
  B_ij=-B_ji). Write the labels (p_i,z_i). The scalar evaluation on
  an R-word is exactly the linear character of the uncompressed
  doubled log with coefficients z_i on a_i and B(p_j,p_i) on
  the W_ij convention above. This follows by induction on word
  length, since both have the same multiplication correction and
  same values on signed generators. Require this scalar to be zero
  on every forbidden fourth power and nonzero on t.
  For an independent group-theoretic proof that it separates t^2
  from D2, lift the labels and the alternating B to Z/8 (choose
  skew lifts, not independent entries). Every s^2 with s in S has
  scalar 2 z(s)=0 modulo 8. Since S contains all R-conjugates of s,
  z(r s r^-1)-z(s)=2 B(a(r),a(s)) modulo 4 is zero, so
  B(a(s_i),a(s_j)) is even for all s_i,s_j in S. Consequently the
  scalar multiplication correction of their squares is divisible
  by 8. All products of these squares and inverses have scalar zero.
  But t^2 has scalar 2 z(t) nonzero modulo 8. This is independent
  of any assumption that the scalar coordinate itself is a
  homomorphism on all of R.

These formats can represent the appropriate separating characters
without trusting compression: for 120, a scalar functional on the
augmented space with projected parity P and central coefficients
is realized by taking B to be its evaluations on the cocycle and
the labels to contain the parity projection and central offsets.
For 240, one may always take p_i=e_i and B equal to the alternating
matrix of a separating log character; smaller factorizations are
optional. The full matrix may be expensive; no feasibility estimate
for the worst case is asserted.

## Exhaustive forbidden-fiber check using a polynomial identity

This is an independent finite test, not sampling. For each forbidden
q of order k=1,2,4, take the tree word t_q. All lifts are r t_q
with r in R. At starting vertices 1,q,...,q^(k-1), evaluate r
as a tuple h in K^k; these are homomorphisms on R by path concatenation.
Let H be the subgroup of K^k generated by the tuples of the original
Schreier basis words. Let c_i be the value of the tree word at q^i.
The value of (r t_q)^4 at the root is exactly
    P(h)=(h_0 c_0 ... h_(k-1) c_(k-1))^(4/k).
This uses actual path products, not a guessed action of Q on K.

Write alpha(h) for the tuple of abelian coordinates. If Z(h) is
the scalar coordinate of P(h), then
    Z(h h') - Z(h) - Z(h') + Z(1)
is bilinear in alpha(h), alpha(h'). To see this, expand the
product: its scalar is the sum of the z-coordinates, constants
and pairwise B-terms in the a-coordinates. Taking the e-th power
adds binom(e,2) B(A,A) to e times that scalar, where A is the sum
of the a-coordinates. Substituting h h' adds the bilinear
B(a_i,a_i') to the z_i and replaces a_i by a_i+a_i'. All constant
and linear terms cancel; the remaining mixed terms are bilinear.
In particular the defect can be checked on any module basis of
the span of alpha(H), with arbitrary zero scalar coordinates
for the basis vectors. They need not be actual elements of H.

The verifier checks P(1), P(g) on every original Schreier generator
tuple g, and the scalar defect on every ordered pair of a basis
of the projected module span. For mode 120 it also checks the full
coordinates on the constant and each generator; the abelian part
of P minus its constant is additive. If all checks pass then the
scalar coordinate restricts to an additive homomorphism on H,
vanishing on its generating tuples, and consequently all required
P(h) vanish (full coordinates or scalar as appropriate). This
proves completeness of the test for a supplied separator, including
arbitrary inverses and powers of kernel generators. No closure of a
compressed matrix or unverified orbit is assumed.

The modular span algorithm keeps pivots of valuation 0 or 1 over
Z/4 and reinserts annihilator multiples of a nonunit pivot. When
a smaller valuation arrives it replaces the pivot and reinserts
the old row. Each insertion preserves the generated span, and
reductions advance the first nonzero coordinate or decrease a pivot
valuation. Dropping the torsion tails would be incorrect.

## Reproduction, limitations and next work

    node Lucchini/Research/agent03_power_certificates.js --self-test
    node Lucchini/Research/agent03_power_certificates.js certificate.json

JSON schema:
    {"kind":"member","mode":120,"terms":[{"word":[1,-2,3],"coefficient":1}]}
or
    {"kind":"nonmember","mode":240,"bilinear":[[0,1],[3,0]],"labels":[[1,0,0],...]}
The snippets are format illustrations, not actual crown certificates.
The word letters are signed 1-based free generators; labels follow
the deterministic original Schreier order, not a compressed basis.
Use mode 120 or 240. Exit 0 on acceptance, 1 on rejection; malformed
data throw. The final target is x^4 for 120 and x^8 for 240.

V8 execution of the exact submitted checker function passed 800
deterministic modular-span comparisons against explicit finite
enumeration, and 240 comparisons of the nonmembership algorithm
against enumeration of the full tuple subgroup on a tiny quotient.
Both outcomes and deliberate invalid positive/negative certificates
were exercised. Reconstructed the #96 crown with 30,721 original
Schreier generators and 3,916 forbidden elements. These are
regressions; the separate actual-crown replay is described below.
The dense bilinear implementation and all-fiber traversal are
intentionally simple; large instances need bit-packing and/or
validated shortcuts. No full-crown runtime measurement is claimed.

## Independent complete replay of #93's exponent-120 witness

The pinned #93 data are from commit
`afc05a679facc943f224a23921c60b7a416f6ddb`, paths
`research/certificates/crown-exp120-v1/sample.dual.gz` and
`research/certificates/crown-exp120-v1/frame.jsonl.gz`.
The #93 marking puts the translation first, followed by the order-three
and order-five generators; vertices are BFS-numbered. The adapter
rebuilds this marking directly and reconstructs all 30,721 original
Schreier generators. It does not reuse #93's search or verifier, pivot
matrix, or orbit file. The separator and the frame are certificate
inputs, not trusted conclusions.

### Why the accelerated check covers the original group

Let A=R_4/Phi(R_4) be the full binary parity space of the relatively
free class-two exponent-four group R_4, and P:A->U be the map read from
the original generator labels. Find one actual Schreier generator
r_i for every coordinate vector e_i in U; this also proves P onto.
For each marked generator g evaluate conjugation of *every* original
Schreier generator at its actual translated Cayley path, and compare
its parity to the product of the r_i images selected by its P parity.
This proves P composed with conjugation by g factors through P.
The resulting map on U is invertible, since conjugation and P are
surjective. Thus ker P is F-invariant.

In R_4, the central elementary abelian subgroup Phi(R_4) has basis
the squares and commutators of the original free generators. Its
square/commutator map is the universal quadratic map Gamma(A).
Quotient by J=ker(Gamma(A)->Gamma(U)), which is F-invariant by the
equivariance just checked. Every translated separator factors through
J: its square and commutator values factor through its parity M_h P.
In this quotient the preimage Z of zero P is elementary abelian and
central, since a commutator or square involving a zero-P element has
zero projected polar form or square. A basis of Z is given by
  * r_j sigma(P(r_j))^-1 for all nonchosen original generators r_j,
    where sigma is the fixed ascending word of the chosen r_i;
  * the chosen r_i squared, and their pairwise commutators.
The first family projects to a basis of ker P in A and the second to
the square/commutator basis of Gamma(U). This argument is just the
free class-two normal form with a parity basis extending the kernel;
it does not assume that a search-generated rank is exact.

For any Q vertex h, walking an R word from h gives the value of its
conjugation by the actual tree word to h in the original map: both
tree legs at the root have zero labels. The scalar values on the
displayed Z basis are therefore a linear character on Z. The code
calculates the values by translated original-generator images,
using their scalar differences from sigma, squares, and polar
pairings; it checks the parity comparison at every visited vertex.
Conjugation acts linearly on Z, and inner action by R is trivial
there, so right-multiplication of h by the three marked generators
gives the action on these characters. Starting at 1, enqueue the
three successors of each linearly independent character. Once the
queue is exhausted, the span is invariant and contains the entire
Q orbit. This is a proof of orbit coverage, not just a rank guess.

Let N be the intersection of the kernels of all translated
separator homomorphisms on R_4. It is F-normal. Its membership is
equivalent to zero P and vanishing on the independently computed
basis of characters. The 30,548 frame words are checked to be
genuine forbidden fourth powers, of independent full original
parities and in N. Their parities span ker P, since n-d=30,548.
Together with the 173 chosen Schreier generators they span the
Frattini quotient of the finite 2-group R_4, hence generate it.
Thus the chosen generators alone generate R_4/N.

For each forbidden Q conjugacy class representative q (other than
identity, which is automatic by exponent four), and each orbit
basis vertex h, form the actual tuple of path images at
h,hq,...,hq^(k-1). The polynomial P(h_tuple) from the previous
section applies with exponent 4/k. Check the constant and the 173
chosen generators in every translated map. For k=2 the scalar
defect is the polar pairing of the sums of their two parity
components. For k=4 the constant and single checks imply zero
total parity. Writing a_i,b_i for the four tuple parities, the
mixed defect is then sum_(i<j) polar(a_j,b_i): expand the bilinear
collection defect, use sum_i a_i=sum_i b_i=0, and cancel in F2.
The packed verifier checks every ordered pair by 32-bit dot
products; it also walks a separate literal fourth-power word for
four pairs per (q,h). The defect is bilinear, so the checks on
generators imply all tuple products, not just the sampled words.

Since N is F-normal, replacing a kernel word by a word in the
chosen generators modulo N does not change its fourth power
after adjoining the same t_q modulo N. The forbidden set is
conjugacy invariant and the verifier enumerates the Q conjugacy
classes itself. The tests prove that all forbidden fourth powers
are in N, whereas the original separator sends x^4 to (0,1).
In particular x^4 is not in D1. The index [R_4:N] is finite:
parity dimension 173 and at most 66 scalar character bits. This
is the required separating group homomorphism from the original
Schreier kernel, not merely nonmembership in a compressed
necessary relation space.

### Actual execution results (V8, exact pinned inputs)

* Original target: (0,1); 3,916 forbidden representative-word
  fourth powers checked directly at the root.
* Original frame: 30,548 genuine words; full original parity
  rank 30,548.
* Separate all-original-generator tests for BFS vertices q=21
  (order two) and q=34 (order four): each 30,721 single checks
  and 29,929 bilinear checks, projected tuple rank 173.
* Complete independent orbit: 141 vertices processed, 66
  independent characters, 2,016,168 translated frame checks.
  The 26,836 distinct original projected parities are cached.
* All 21 nonidentity forbidden Q conjugacy classes: 1,386
  constant checks, 239,778 single checks, 41,481,594 ordered
  pair checks, 5,544 literal free-word pair checks. All passed.
  The tested BFS representatives are
  21,34,36,41,259,271,276,510,524,536,543,551,576,580,594,
  604,1137,1202,1353,9629,9674.

Execution was split into orbit batches of 10,25,30,30,30,16
vertices and representative batches of 5,5,5,6 due to the
single-invocation timeout. Each orbit batch used the checkpoint
written by the preceding successful invocation; the final
complete orbit output was recorded in commit
`b8e16a534253d0e36a12ed9066adc2c5aaf66bf3`.
The pair batches covered disjoint consecutive ranges 0--4,
5--9, 10--14, 15--20. The ordinary command below does **not**
trust any checkpoint: it recomputes the full orbit and all
pairs from the two certificate inputs.

    git fetch origin pull/93/head
    git show afc05a679facc943f224a23921c60b7a416f6ddb:research/certificates/crown-exp120-v1/sample.dual.gz > /tmp/agent03-sample.dual.gz
    git show afc05a679facc943f224a23921c60b7a416f6ddb:research/certificates/crown-exp120-v1/frame.jsonl.gz > /tmp/agent03-frame.jsonl.gz
    node Lucchini/Research/agent03_crown93_adapter.js /tmp/agent03-sample.dual.gz /tmp/agent03-frame.jsonl.gz 21 34
    node Lucchini/Research/agent03_crown93_core.js /tmp/agent03-sample.dual.gz /tmp/agent03-frame.jsonl.gz

The full nonmembership computation for #93's exponent-120
candidate is independently reproduced. The direct all-3,916-
fiber traversal need not be completed because the proved
normal-core criterion covers every fiber. No exponent-240
candidate is claimed from this experiment. This is a complete
computational certificate replay with the mathematical bridge
above, not a Lean-kernel proof of the counterexample. The
remaining obligation is formalization of this bridge and
integration with the crown obstruction (#18 / #93), including
the exact target statement and exponent.

The accompanying Lean file is a candidate for the generic
original-relator membership and group/linear separation lemmas.
The finite word collector, doubled-log bridge, polynomial identity,
and actual certificate data are not yet Lean-formalized.
Lean/Lake/Elan were unavailable; git ls-remote failed with
`Could not resolve host: github.com`. Repository cache, unittest
and verify.py not run. No formal graph node or linked edge claimed.
No changes to Target, Result, STATUS, proof graph or verifier.
Reproduce with Lean v4.36.0 and Mathlib v4.36.0:

    lake exe cache get
    lake env lean Lucchini/Research/Agent03PowerCertificates.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Independent review #5 required. No issue closed.
