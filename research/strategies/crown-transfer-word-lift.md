# Word-level input for the class-two crown calculation

Refs [#3](https://github.com/porarrirr/lucchini-20-49/issues/3),
[#52](https://github.com/porarrirr/lucchini-20-49/pull/52),
[#54](https://github.com/porarrirr/lucchini-20-49/pull/54),
[#74](https://github.com/porarrirr/lucchini-20-49/pull/74).
Scope: reproduce a fixed, global calculation in the **free three-generator
marking** of #52; lift its rows to actual fourth-power relators; identify
the missing commutator correction. No nonabelian membership or
nonmembership claim is made here.

## From a transfer row to actual words

Let Q be the fixed crown of order 15360, and F the marked free group with
kernel R. For a forbidden cyclic subgroup C=<q> of order k=2 or 4, consider
the quotient of the right Cayley graph by left C-translation. The
identity coset is the base vertex. A signed quotient loop with word w has
lift from 1 ending at q^j, for 0<=j<k. Choose a word tau taking 1 to q.
The signed loop u=w tau^(1-j) lifts from 1 to q, so repeating u exactly
k times traverses its transfer once. Consequently the signed edge chain
of u^4 is (4/k) times the transfer of u. Subtract the extra contribution
(1-j) of tau^4 to recover the scaled transfer of w. At word level choose
the ordered product

    (w tau^(1-j))^4 (tau^4)^(j-1).

Both base words project into C, with the first projecting exactly to q.
They are valid forbidden powers (using the inverse base word for a
negative power). The identity is allowed as a forbidden image. The
chosen group word has the requisite abelianization, not an assumed
unique lift. If w ends at a nongenerator of C, simply walking w^4 from
orbit representatives would overcount by gcd(j,k); the tau correction
avoids this defect.

The rooted spanning tree gives a Schreier basis: traverse signed Cayley
edges, omit tree edges, and read remaining signed edges in their actual
order. This step keeps the information lost by summing edges first.
An optional JSONL stream lists one [start Cayley vertex, signed generator
word] for each fourth power, so a checker can replay the exact words or
evaluate constituent factors in a different coordinate quotient. The
current stream uses the root as start everywhere.

## Concrete calculation

The certificate regenerated from the pinned #52 marking has 30,803
transfer rows. In its listed order the reconstruction yields 56,446
fourth-power factors and exactly matches x^4 on all 46,080 signed edge
coordinates modulo four. But the resulting ordered word product is
**not** x^4 in the free class-two exponent-four relation kernel.
For example, under simultaneously computed D8 maps, the first
deterministic batch has 38 of 64 nonzero commutator coordinates
(mask ac54c9f3f8a9b3fb). D8 here denotes the dihedral group of order
eight. Each lane sends a Schreier generator to a^u b^v for two
reflections a,b and assigned bits u,v, collecting the central
[b,a] coordinate while traversing the word.

The result is a falsification of the literal word identity for this
chosen replay, not a separating character for the quotient by all
forbidden powers. In particular the D8 maps do not kill the forbidden
factors, so this is not a counterexample to Lucchini. Even when the
lane maps are reduced modulo the parity span of the certificate
factors (thus killing their commutators with all generators), the
correction persists in 45 of 64 lanes for the fixed seed. Even powers,
central relators, and the full conjugacy closure still need to be
treated. The parity quotient of the sparse membership certificate
alone has dimension 15447: it is a poor choice for the whole parity
preprocessing. The larger selected-row stream gives rank 30540 of 30721 and leaves
dimension **181**, so the exterior-square bound is **16290**, plus
181 square coordinates for the exponent-120 calculation. All
112353 reconstructed factors are themselves verified to have
forbidden image. Treat these dimensions as upper bounds: extra
relations may shrink the quotient further.

## Reproduction and handoff

Use the sources from #52 at immutable
`ba6c467846f05ec7a5c1bce4f924eee22d6076ec` in a scratch directory:
`crown_lattice_solver.cpp` and `crown_lattice_certify.cpp`. The
pinned solver does not compile as written: in `add1`,
`auto &v=basis[p].b` gives a vector, but it is used as a Row. The first
error with GCC is “class std::vector<long unsigned int> has no member
named b”. The scratch-only fix below makes the expression refer to Row;
it does not change row arithmetic.

    sed -i '/^void add1/s/auto \&v=basis\[p\]\.b/auto \&v=basis[p]/' crown_lattice_solver.cpp
    g++ -O3 -std=c++17 crown_lattice_solver.cpp -o solver
    g++ -O3 -std=c++17 crown_lattice_certify.cpp -o certify
    ./solver selected.txt
    ./certify selected.txt cert.txt

From this PR's checkout run:

    python3 Lucchini/Research/crown_word_lift.py <path>/cert.txt --word-stream <path>/words.jsonl --parity-quotient
    python3 Lucchini/Research/crown_word_lift.py <path>/selected.txt --word-stream <path>/selected_words.jsonl --parity-quotient --rows-only

The next unresolved obligation is central membership after imposing
the chosen odd-parity factors as relators, collecting the remaining
central residuals from those words and all necessary mixed and global
conjugate rows. For the exponent-120 test, row-rank compression is
legitimate by choosing independent odd-parity relators and extending
their classes to a basis of the Frattini quotient. The chosen
relators together with the retained generators form a free basis of
the relatively free finite kernel: they generate by the finite
2-group Frattini theorem; the substitution endomorphism is then
surjective and hence bijective. Quotienting by those relators leaves a
free class-two exponent-four kernel on the retained variables. This
constructive operation is different from setting their linearized
images to zero while discarding central phases. The exponent-240
test of #74, in which the imposed relators are squared, retains the
additional doubled-log syzygies; the exponent-120 compression is
not a license to drop them.

## Exact restricted central residual, not just lane tests

The companion C++20 checker accepts the optional `--signed-chords`
binary stream: little-endian uint32 rank, then records consisting of
uint32 length and that many int32 signed, one-based Schreier letters.
The first record is the target; the remainder are relators. It checks
membership in the normal closure inside R's relatively free
class-two exponent-four quotient. It does not implicitly impose
additional F-conjugates.

Let P be the computed projection of original generator parities to
the d retained coordinates. Map generator i to the ascending product
of retained generators with parity P(e_i), initially with no extra
central factor. Each supplied relator has zero projected parity and
evaluates in the elementary abelian central layer `C0`, with square
coordinates and pairwise commutator coordinates. An arbitrary change
of generator i by a central element c_i changes a word by the XOR
sum of the c_i selected by the *original* parity of the word.
Gaussian elimination on the original parity rows with the current
central evaluations attached gives precisely:
(1) independent equations with freely solvable central corrections,
and (2) consistency constraints on C0 from every dependent row.
By the free-basis argument above, after imposing the independent
relators there are no other equations on C0. Quotient by the
dependent central rows then gives exactly the quotient by the
supplied relators. This proves the checker criterion without assuming
that the projected canonical sections kill odd-parity relations
before corrections. The target has original parity zero, so its
evaluation does not change under the c_i corrections.

Reproduce the restricted calculation:

    python3 Lucchini/Research/crown_word_lift.py /path/selected.txt --word-stream /tmp/selected_words.jsonl --rows-only --signed-chords /tmp/selected_words.bin
    g++ -O3 -std=c++20 Lucchini/Research/crown_central_residual.cpp -o /tmp/crown_central_residual
    python3 Lucchini/Research/check_crown_central_residual.py /tmp/crown_central_residual
    /tmp/crown_central_residual /tmp/selected_words.bin

The independent regression enumerates the entire rank-two, 32-element
relatively free group directly and compares 180 membership decisions.
For the 112,353 lifted selected factors, the checker finds central
rank 8555 and **survival in this restricted quotient** (exit 2).
This is not survival with all forbidden relators. Additional genuine
relators can be included with `--generator-conjugates` (one step of
conjugation by each marked generator) or `--sample 30000` (deterministic
constant/single/pair lift tests). Neither option claims exhaustion.

## Independent separator and deterministic row challenge

The C++ evaluator optionally takes a second output path. For a surviving
target it writes an explicit homomorphism on the free relation kernel.
Let M be the central span after elimination and t the nonzero reduced
target. Choose a nonpivot coordinate of t and extend its evaluation,
by triangular back substitution, to a linear functional on C0
annihilating M and taking value 1 on t. The decorated parity echelon
rows give scalar central shifts for the original generator images:
choose zero shift on free coordinates and solve on pivots in ascending
order. This solves every supplied relator equation. The result is a
map to a 2-group with underlying set F2^d x F2 and product
(a,s)(b,t)=(a+b,s+t+omega(a,b)), where omega is bilinear,
with diagonal entries the square mask and lower-triangular entries
the commutator masks. The central component of an inverse differs
by omega(a,a). This product is associative by bilinearity and the
group has class at most two and exponent dividing four.

Independent Python replay reads only the serialized generator images
and bilinear form. It does not use the C++ projection or elimination
tables, and checks every input word and the target. On small cases
the same replay checks every exported separator alongside complete
enumeration of the 32-element relatively free kernel.

A deterministic challenge computes actual forbidden powers at marked
or sampled starting vertices of the Cayley graph, retaining only rows
rejected by this specific map. A rejected row proves that the
particular separator does not descend to the required universal
quotient. It does not prove that no separator exists. Conversely, if
elimination with the added genuine rows kills the target, that
limited set is already sufficient to kill the target in the full
class-two exponent-four quotient. The challenge is not exhaustive.

    python3 Lucchini/Research/crown_word_lift.py /path/selected.txt --word-stream /tmp/sample.jsonl --rows-only --signed-chords /tmp/sample.bin --sample 30000
    /tmp/crown_central_residual /tmp/sample.bin /tmp/sample.dual
    python3 Lucchini/Research/check_crown_central_dual.py /tmp/sample.bin /tmp/sample.dual --cut /tmp/cut1.bin
    /tmp/crown_central_residual /tmp/cut1.bin /tmp/cut1.dual

Expected solver exit code 2 means survival for exactly the input list,
not a computation failure. A complete selective extension additionally
requires the full global forbidden-relator closure (compare #96).

With seed 2049 and 30,000 genuine additional rows, the input had
142,353 relator words. The C++ solve left 173 parity dimensions and
central rank 14,430 of 15,051; the independently replayed separator
annihilated every one of the 142,353 words and took value one on the
target. The serialized separator SHA256 is
`c345c8702be2693bfad3e800b872c31487e8846465c417bf111137088f2d9c58`.
Independent reproduction of #96's *binary* stage measured the same
dimension, produced its exact published basis digest, and passed
92,163 generator-equivariance, 15 constant, and 2,595 norm-basis
checks. This binary confirmation is not a decision of #96's
augmented central stage.

### From one separator to a normal-core test

The observed single separator passes 449,412 selected root and
one-step conjugate words and a separate 115,660-candidate challenge,
but its kernel is **not** F-normal. The first marked generator
changes the commutator of retained basis elements 2 and 1 from zero
to nonzero. Taking the normal core rather than asserting descent
addresses exactly this defect.

Write P for the 173-dimensional projected parity. For each q in Q
conjugate the original separator by a tree lift of q. The new parity
is M_q P. Write the scalar coordinate in canonical lower-triangular
form over the *same* P by subtracting the scalar coordinate of the
ascending product of the images of the retained representatives.
The normalized signature consists of its square and commutator form
and the resulting central offsets of the original Schreier generators.
For elements with P=0, evaluating the signature agrees with evaluating
the conjugate. Changing a tree lift changes the scalar coordinate
by the commutator with an element of the relation kernel, hence by a
linear function of P removed by normalization. Precomposition by
any marked generator followed by normalization is linear on these
signatures: the bilinear forms pull back by the parity action and
every new scalar offset is a linear expression in the old form and
offsets. Thus a Gaussian orbit traversal that expands only independent
signatures is exact. The computed full signature span has dimension
**66**, obtained after 141 actual conjugations, not 15,360; the
quadratic projection has the same rank, and its alternating part
has rank 64. The P action itself passed 92,163 original-generator
equivariance checks, all 3,916 forbidden constants, and 3,806
norm tests on a parity basis across the 22 forbidden conjugacy classes
(including the identity).

For completeness of the next test, construct the finite quotient
of R by the intersection of the kernels of all conjugates of the
separator. This intersection is F-normal, and equals the intersection
for the signature basis only: the parity must vanish in either
kernel, after which the signatures give scalar tests. First check
that actual forbidden words whose original parities span ker P
vanish in every one of the 66 maps. Then the retained 173 words
generate the resulting kernel: the original free class-two
exponent-four group is generated by these words together with the
independent forbidden words, by the Frattini argument above, and
the latter vanish. Finally, for each of the 21 nonidentity forbidden
conjugacy classes, check the fourth power of a tree lift, the norms
of the 173 retained generators, and their ordered-pair mixed
defects in every orbit-basis map. The identity fiber needs no
check because the kernel has exponent dividing four. The exact
pair criterion in #54 then implies that **all** forbidden fourth
powers vanish in the F-normal quotient. The good fourth power
is nontrivial if the original separator still evaluates it to one.

    python3 Lucchini/Research/verify_crown_dual_extension.py /tmp/sample.dual
    # Exits 2 on the observed failure of a single map to descend.
    python3 Lucchini/Research/verify_crown_dual_extension.py /tmp/sample.dual --form-orbit --signature-orbit /tmp/orbit-basis.txt
    python3 Lucchini/Research/check_crown_dual_core.py /tmp/sample.dual /tmp/sample.jsonl /tmp/orbit-basis.txt

An auxiliary input flag such as `--signature-orbit` does not assert
that every forbidden word vanishes. Only the last command's complete
verification could justify that inference; distinguish an explicit
failed test, an incomplete run, and a complete verification.

If the normal-core verification succeeds, the resulting finite
group really is a candidate counterexample, not just a local
extension. Here is the group-theoretic implication, independently of
the arithmetic. Put G=F/N for the core N, K=R/N, and Q=G/K.
The kernel K is a finite 2-group of exponent dividing four. In Q
the good elements have order two, so each lift has order dividing
eight, and all bad 2-elements lift to elements of order dividing
four by the test. Nontrivial x^4 gives a lift of order eight.
Since Q has odd prime parts 3 and 5 and K is a 2-group, exp G=120.

Suppose a subgroup of G has exponent 120. Its image L in Q has
order divisible by 3 and 5 and contains a good translation. Its
further image in H=SL2(4)≅A5 is H: no proper subgroup has order
divisible by 15 (order 15 would be cyclic, and index two contradicts
simplicity). Thus L∩W is an H-submodule. The natural module V is
irreducible over F2 since H is transitive on its nonzero vectors;
its equivariant endomorphisms are precisely F4 scalars, since the
stabilizer of e1 fixes exactly the line F4 e1 and H is transitive.
Every proper H-submodule of V⊕V has all vectors with dependent
coordinates: its first projection either vanishes or is onto, and
in the latter case a proper submodule is the graph of a scalar
endomorphism. The good translation has independent coordinates,
so L contains W and equals Q.

Finally Q is not two-generated. Given any two elements projecting
onto generators h1,h2 of H, form the two pairs of V-coordinates in
V×V, one for each copy of V. The image of the evaluation of crossed
homomorphisms d:H→V at h1,h2 has dimension at least three over F4:
evaluation is injective, coboundaries have dimension two, and a
non-inner crossed homomorphism is d([[a,b],[c,d]])=((ab)^2,(cd)^2).
The latter identity follows by acting on e1e2 in the symmetric
square, whose quotient by span(e1^2,e2^2) is trivial, and then
untwisting Frobenius by squaring. Its value is zero on a nontrivial
diagonal torus element with no fixed vector, but nonzero on an
upper transvection, so it is not a coboundary. In the at most
one-dimensional quotient of V×V by the evaluation image, the two
coordinate pairs are linearly dependent. A nonzero F4-linear
combination of the two V copies then maps both alleged generators
into the proper graph of a crossed homomorphism in V⋊H. This
excludes a generating pair of Q, and hence excludes a two-generated
subgroup of G of exponent 120. This implication is paper-level and
would need independent review and Lean integration for the final
repository endpoint.

## Completed computational normal-core candidate

The verifier finished with exit 0:

    FRAME: 30548 independent genuine forbidden powers
    COMPLETE NORMAL-CORE VERIFIED: 66 orbit maps; 239778 norm and 41481594 mixed checks

All 66 maps kill the 30,548 independent frame words. Each of the 21
nonidentity forbidden conjugacy classes passed the constant, single and
ordered-pair tests in every basis map. A second code path walked 12,000
literal fourth powers of retained-generator pairs. The original
separator takes value one on the good target. The independent
`verify_crown_obstruction.py` check passed 3,600 cocycle identities,
2,280 generating H pairs, 480 order-three/order-five pairs and 180
full-rank translation spans. Use the paper implication above:
this is a candidate counterexample of exponent 120. Computational
verification and the paper proof need independent review. No Lean
proof of the conjecture's negation has yet been integrated.

For this explicit normal-core construction, K has order 2^239:
its parity E has dimension 173, and its central layer generated by
squares and commutators has dimension 66. Indeed its images on those
coordinates are the 66 independent quadratic signatures (the
quadratic projection retains their full orbit rank); each coordinate
is realized by a square or commutator of the retained generators.
The 30,548 independent odd relators kill the discarded parity
directions without introducing additional generators. Therefore
G has order 15360*2^239 = 15*2^249. No minimality is asserted.

Deterministic input digests (SHA256):

    sample.bin         f72fa76c8778c9a1ef445458820d92cf8fa1dfc6a3f6528619b885dcd8bccc21
    sample.dual        c345c8702be2693bfad3e800b872c31487e8846465c417bf111137088f2d9c58
    orbit-basis.txt    3066536d1d386dd1cd3c07d167acf646bec419d2b7cdb89d79f37632b572aa23
    frame-indices.txt  e29e50efc03f58f82716e915c3a405b2a7efc4c89fdd0d2c7e124a42160ab30c

Optional faster frame path (the Python checker still checks independence
of the selected rows and that every row is a genuine forbidden power):

    /tmp/crown_central_residual /tmp/sample.bin --frame /tmp/frame-indices.txt
    python3 Lucchini/Research/check_crown_dual_core.py /tmp/sample.dual /tmp/sample.jsonl /tmp/orbit-basis.txt --frame-indices /tmp/frame-indices.txt
    python3 Lucchini/Research/verify_crown_obstruction.py

Next: independent mathematical and source review for #5, including
the orbit-normalization proof and transfer word provenance; duplicate
the full certificate replay from a clean checkout; formalize the
finite checker, the normal-core construction, and the crown
obstruction before changing Result, the route, or the parent issue.
The ordinary existing Lean verifier passes but does not check this
candidate. The independent #96 full augmented closure run has not
been used as evidence for the completed normal-core test.
