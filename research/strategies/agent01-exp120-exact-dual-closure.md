# Agent 01: independent exact dual closure for #96 (exponent 120)

Refs [#1](https://github.com/porarrirr/lucchini-20-49/issues/1),
[#3](https://github.com/porarrirr/lucchini-20-49/issues/3),
[#5](https://github.com/porarrirr/lucchini-20-49/issues/5),
[#54](https://github.com/porarrirr/lucchini-20-49/pull/54),
[#93](https://github.com/porarrirr/lucchini-20-49/pull/93),
[#96](https://github.com/porarrirr/lucchini-20-49/pull/96).
Role: mathematical research (independent verification), exploration, graph node
`target`. Base main: `90ec05d5ebe369ee41f57848588019c944469237`.
No graph status or formal declarations changed.

## Result and precise scope

The marked fourth power survives the span of **all** forbidden
relations in #96's augmented binary class-two exponent-four envelope,
not just a sampled set. This is a dual nonmembership decision rather
than a computation of the full primal row-space rank. The separating
certificate is #93's newly published normal-core construction (same
certificate data, not a new search); the independent implementation
`Lucchini/Research/agent01_exp120_replay.js` checks the whole certificate
without importing #93's Python or C++ verifier. The following proof
also transports its result from #93's free marking to #96's marking.
All arithmetic checks below finished; no Lean verification.

## Definitions and independence of the marking

Let W=M2(F4) with H=SL2(F4) acting by left multiplication, and
Q=W semidirect H. Call a translation good if its matrix is invertible.
The forbidden images are identity and all other elements of order 2
or 4, excluding the good translations. In both free markings the
distinguished generator x projects to the translation I (encoded 65);
the other two project to H. Let F_j be the rank-three free group
mapping onto Q with kernel R_j (j=93,96).

There is a homomorphism phi:F_96 -> F_93 over Q taking x_96 to x_93:
choose words projecting to each of the two remaining marked images,
which exist by surjectivity. It need not be injective or surjective.
Thus if G=F_93/N is a finite extension with class-two exponent-dividing-4
kernel K, all forbidden fourth powers trivial and x_93^4 nontrivial,
the composition F_96 -> G has exactly the necessary properties:
R_96 maps into K, every forbidden fourth power is killed, and
x_96^4 has nontrivial image.

To check the additional central compression in #96, put
A=R_96/(R_96^2[R_96,R_96]) and let D be the invariant span of the
parities of the genuine forbidden seed relations used there.
Every such word maps to identity in K. Therefore the map from A to
K/Phi(K) kills D. In any class-two exponent-dividing-4 group,
Phi(K)=K^2[K,K] is central elementary abelian: squares are central
and of order at most two, and commutators have order at most two
(by the class-two collection formula for fourth powers).
Squares and commutators depend only on the Frattini parity. The
natural central quadratic map from the free envelope Gamma(A) to
Phi(K) consequently factors through Gamma(A/D).
This proves that the map descends through #96's central compression,
not just through its uncompressed free kernel. Its restriction to
the central elementary abelian augmented space D x Gamma(A/D) is
linear and kills every genuine forbidden relation, every conjugate
and every binary sum. In particular, composing with the scalar
map corresponding to the identity in #93's orbit gives a linear
functional there, since the image of every element of D has zero
parity in that scalar map. Its value on x_96^4 is 1.
Thus the #96 target is outside the full forbidden row space.
No enumeration of all primal pivot rows or assumption of equal
Schreier coordinates in the two markings is needed.

## Why the finite replay covers every forbidden lift

Use F=F_93, R=R_93. A spanning tree of the right Cayley graph of Q
identifies R as free on 30721 signed chords. The dual defines a
homomorphism f:R -> E into a class-two group E with underlying
F2^173 x F2 and multiplication
(a,s)(b,t)=(a+b,s+t+omega(a,b)) for the encoded bilinear omega.
Associativity follows from bilinearity, inverses add omega(a,a),
commutators are central of order at most two and fourth powers are 1.
Write P for its parity map and R0=ker P. Chosen retained chord
generators b_i map to a parity basis, i=1,...,173.

**Equivariance and orbit.** The independent replay checks the induced
parity action of each of the three free generators on every chord.
Since conjugation on original parity is invertible and P is onto,
these induced maps are invertible and R0 is F-normal. For a tree
lift t_h of h in Q define f_h(r)=f(t_h r t_h^-1). This is exactly
evaluation of the closed path at start vertex h: tree prefix and
suffix contribute no chord letters. On R0 its image is in the
scalar central subgroup, so it gives a binary character chi_h.

For clarity, the normalized signature stores evaluations of chi_h on
d_i=r_i b(P(r_i))^-1 (where b is the ascending product of chosen
basis lifts), b_i^2, and [b_i,b_j]. These elements normally generate
R0: imposing them on R leaves an elementary abelian group generated
by 173 retained elements, and P is still onto that dimension.
All chi_h are invariant under conjugation by R because their images
on R0 are central. Thus the signature determines chi_h; taking a
linear combination of signatures is exactly taking the same linear
combination of the characters. Translation h -> h g corresponds to
precomposition with the action of a free generator g on R0, up to
conjugation by R, so it induces a linear map on the signatures.
Keeping independent signatures and expanding their three successors
therefore computes the complete orbit span; no assumption that a
single scalar kernel descends is used.

Set N=intersection over h in Q of ker f_h. This is F-normal: the
kernel of f is normal in R and conjugation by F permutes these
conjugate kernels. The 66 independent orbit signatures include the
identity representative. Membership in their joint kernel forces
P=0, where the span proof implies membership in every remaining
conjugate kernel. Consequently the 66 actual maps suffice to define N.
The quotient R/N embeds in a product of finite class-two groups of
exponent dividing four. On R0 the 66 independent characters give an
onto map to F2^66 (otherwise the image has a nonzero annihilator),
and P has rank 173. This independently establishes |K|=2^239,
without needing an additional claim about the rank of the
commutator-only projection.

**Frame.** The input frame contains 30548 actual words w, not
unverified parity vectors. The program checks each word's image in
Q is forbidden and the signed path for w^4 closes. Exact XOR
elimination on the original 30721 parity coordinates gives rank
30548. Every w^4 vanishes in every one of the 66 orbit maps, hence
in K. Their parities lie in ker P, whose dimension is precisely
30548. The frame and the 173 retained generators therefore generate
the Frattini quotient of the finite relatively free class-two
exponent-four kernel. By the Burnside basis theorem they generate
the kernel itself before quotienting; after killing the frame the
173 retained elements generate K.

**All lifts.** For each of the 21 nonidentity forbidden conjugacy
classes choose the tree lift t. Write T(k)=t k t^-1 and
N_T(k)=prod_{i=0}^3 T^i(k), in this order.
For any k in K, (kt)^4=N_T(k)t^4. Collection in a class-two group gives
N_T(uv)=N_T(u)N_T(v) prod_{i<j}[T^i(v),T^j(u)] (the commutator
sign is immaterial since commutators have exponent two).
The mixed factor is bilinear in u and v modulo Phi(K) because
commutators with squares and commutators vanish. Checking all
ordered pairs of the retained generating basis therefore makes the
mixed factor identically trivial. Checking N_T(b_i)=1 for each
generator then makes N_T trivial on all of K. The replay checks
t^4=1, every N_T(b_i)=1 and every ordered mixed defect in each of the
66 maps, using actual signed paths and the encoded bilinear form.
These checks prove the corresponding equalities in K. Conjugacy in
Q lifts to conjugacy in F, and all lifts of the representative were
already covered by k t. The identity fiber needs no further check
because K has exponent dividing four. This proves all forbidden
fourth powers vanish, not just those in the input frame.
The identity scalar map evaluates the marked x^4 as (0,1), so x^4
survives in K. The argument for #96 above now applies.

## Independent group-theoretic implication for 20.49

The construction G=F/N has order |Q|*2^239=15*2^249.
The group H has order 60 and acts faithfully on the five projective
lines, giving H=A5 (the kernel of the action is scalar, hence
trivial). H has element orders 1,2,3,5. An odd-order nonidentity
element h of H has no eigenvalue 1 on the natural module: by
determinant one both eigenvalues would be 1, and odd-order
semisimplicity would force h=1. Thus every lift to Q of h has the
same odd order, and its lifts to G have 2-part at most 4.
Other images in Q have order at most four; every forbidden lift
has order dividing 4, and every good lift has order dividing 8
since its square lies in K. Hence exp(G)=120 (the marked x has
order eight, and the quotient has elements of orders three and five).

A subgroup L of G with exponent 120 has image M in Q containing
a good translation and with order divisible by 3 and 5, since
the kernel is a 2-group. Its projection to H has order divisible
by 15. No proper subgroup of A5 has order divisible by 15:
order 15 would be cyclic by Sylow, and order 30 would give an
index-two subgroup, impossible since A5 is generated by 3-cycles.
Thus M projects onto H. Its intersection with W is an H-submodule
containing an invertible translation matrix. The natural module V
is irreducible over F2 (transitivity on nonzero vectors), and its
H-equivariant endomorphisms are exactly F4 scalars: the stabilizer
of e1 fixes only F4 e1 and H acts transitively. In V direct sum V,
a proper submodule either has zero first projection, or projects
onto V with zero second kernel and is the graph of a scalar map
(the alternative second kernel V gives the whole module).
Such a submodule cannot contain independent column vectors.
Hence M contains W, so M=Q.

Q cannot be generated by two elements. For h=[[a,b],[c,d]] the
map delta(h)=((ab)^2,(cd)^2) is an F4-valued-vector crossed
homomorphism. To verify this directly, if k=[[u,v],[w,z]], the
product of the entries of the first row of hk is
a^2 uv+b^2 wz+ab(uz+vw)=a^2 uv+b^2 wz+ab; squaring and using
a^4=a, b^4=b gives delta(hk)_1=delta(h)_1+(h delta(k))_1.
The second row is identical. Delta is non-inner: its value on
a nonidentity diagonal torus element is zero and that element
has no fixed vector, while its value on an upper transvection
with off-diagonal entry one is nonzero. The space of coboundaries
has F4-dimension two, and delta gives a third independent
cocycle. For any generating pair h1,h2 of H, evaluation of
crossed homomorphisms in V x V at that pair is injective, hence
its image has dimension at least three. The two V-coordinate
pairs of any alleged generating pair for Q are linearly
dependent modulo this image (quotient dimension at most one).
A nonzero F4-linear combination of the two copies of V then
defines an onto homomorphism Q -> V semidirect H sending both
alleged generators into the graph of the same cocycle, a proper
subgroup. Contradiction. Therefore no two-generated subgroup
of G has exponent 120. This is a paper-level computational
refutation argument, not a Lean proof and not a claim of a
new independently discovered example distinct from #93.

## Exact replay results

Certificate input from #93 immutable commit
`afc05a679facc943f224a23921c60b7a416f6ddb`:
- `sample.dual.gz` blob `daaf7fceb5378a8168fbed66d2a520e2860b31c7`
- `frame.jsonl.gz` blob `65ee14d5c6cc0471bf5bb993089f5215453d8675`

Both compressed streams were retrieved by immutable ref and decoded
with the independent JS gzip adapter (size and CRC32 checked). The
checker uses uint32 words and BigInt XOR, not floating point rank,
hash equality or a probabilistic test.

- Crown generation: 15360 vertices, 30721 chords, 315 forbidden
  involutions, 3600 order-four elements, 21 nonidentity conjugacy
  representatives. Target scalar 1.
- Parity equivariance: 92163 checks.
- Full normalized orbit: rank 66, 141 visited conjugations
  (43.275 s in the bounded V8 runtime).
- Frame parity rank: 30548 (69803990 exact pivot XORs,
  44.755 s). Rank code is arbitrary-precision integer elimination.
- All 2016168 frame evaluations passed.
- All 1386 constants, 239778 single norms and 41481594 ordered
  mixed tests passed. No failed equality.

For exact audit of the split runtime invocations, the full orbit
in order was:

    3072 3137 4352 8448 4417 8513 4436 256 12800 13568 9728
    12865 13633 9793 3840 11008 2560 6144 15104 1536 5632 11073
    2625 4608 8192 5376 1792 2606 11264 11520 2816 10240 7424
    7936 12288 512 14080 9984 7168 7680 14848 6656 5888 1024
    9216 13824 10752 2048 6912 14592 9472 13312 8704 4864 13056
    768 6400 14336 11776 12032 2304 10496 1280 3584 3328 8960

Frame batches (1-based positions): 1-11, 12-33, 34-55, 56-66;
counts 336028, 672056, 672056, 336028; elapsed 20.764, 37.118,
38.451, 21.931 seconds. Pair batches: 56-66, 1-22, 23-44,
45-55; mixed counts 6913599, 13827198, 13827198, 6913599;
elapsed 22.040, 39.391, 39.787, 21.874 seconds. These partitions
are disjoint and exhaust the exact computed orbit. Each stage also
rechecked group counts, target and parity equivariance.
The rank and pair replay ran from commit
`598daa7d5966a2507508bedf95d9cdd9ee555437`; the final checker
removes the failed trial solvers and makes the successful BigInt
rank the full-mode default. The earlier dense uint32 elimination
hit the runtime limit twice; the sparse incidence trial returned
a runtime RPC error (no mathematical conclusion). No reliance
on them. The full-mode orchestration has not itself been run
as one process here due to the runtime limit; all its mathematical
phases above ran separately and passed.

## Reproduction

From the new branch, with Node.js available, obtain the exact
certificate blobs without merging #93:

    ref=afc05a679facc943f224a23921c60b7a416f6ddb
    git cat-file -e "$ref^{commit}" || git fetch origin "$ref"
    work=$(mktemp -d)
    git show "$ref:research/certificates/crown-exp120-v1/sample.dual.gz" > "$work/sample.dual.gz"
    git show "$ref:research/certificates/crown-exp120-v1/frame.jsonl.gz" > "$work/frame.jsonl.gz"
    sha256sum "$work/sample.dual.gz" "$work/frame.jsonl.gz"
    node Lucchini/Research/agent01_exp120_replay.js "$work/sample.dual.gz" "$work/frame.jsonl.gz"

Expected compressed SHA256 values (as published in #93 README,
not separately recomputed in this run):
`492e44a0b1f5a7af1af522a040f50927e743bd14473dda1c4a1118fa0059316b`
and `9477810237f857df531c33626517def7ca28916a702c810ae19fefe27251458f`.
The full checker should print the exact ranks and counts above
and a SURVIVES conclusion. The adapter is optional; the Node CLI
uses Node's gzip decoder. For bounded runtimes the exported verify
function supports pre, rank-bigint, orbit, frame-part and pair-part;
partial phases never claim a full result. Combine only a verified
rank, the independently computed complete orbit, and a disjoint
exhaustive partition for both frame and pair checks.

## Remaining obligations / handoff

Lean v4.36.0 and Mathlib are pinned in main (mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); neither Lean/Lake/Elan
nor a local checkout was available (direct git DNS failed).
No repository cache, tests, or verifier were run. No Lean theorem,
axiom, admitted proof, Target/Result change or verification shortcut.
Keep draft and graph candidate status, independent review #5.

First outstanding formal goal: formalize the finite class-two
bilinear model and the implication from an exhaustive verified
frame/orbit/mixed certificate to the forbidden-lift condition, then
formalize the crown obstruction and attach a kernel-checkable
certificate. The computational membership question itself is
decided by the dual replay and paper proof; the remaining gap is
formal integration and verification, not a missing forbidden
representative. This result is specifically the exponent-120
fixed-crown branch and does not compute the entire augmented
primal rank or the exponent-240 branch.

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Only after the complete endpoint is formally proved and integrated
should `python3 scripts/verify.py --require-result` be run and the
root issue closed.
