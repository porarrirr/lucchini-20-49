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
