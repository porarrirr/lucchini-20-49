# Independent global nonmembership audit of the exponent-120 crown

Refs #3, #1, #5, #54, #93, #96, #126; target, exploration. Mathematical research / independent verification. The exact fixed-Q exponent-120 augmented membership question is decided **by a dual certificate**, not by completing the primal elimination of every row in #96. The normal-core candidate of #93 was independently replayed on its portable inputs at immutable commit `afc05a679facc943f224a23921c60b7a416f6ddb`. This is exact computational evidence plus a paper-level argument, not a Lean proof or an assertion of a merged final result.

## Exact marking and mathematical criterion

The #96 marking (512,768,65) uses the lexicographic row-major SL2(4) list with the identity first. The first generating order-3/order-5 pair is represented by matrices (0,1,1,1) and (0,1,1,2). The #93 marking encodes the same two matrices as 84,148 and the identity translation as 65, placing the good generator first rather than last. In both cases the action is left multiplication on the two columns of a 2x2 matrix. Permuting the free generators identifies the two marked kernels, BAD fourth-power normal closures and good fourth-power target. The different spanning trees and basis numbering do not affect membership. An independent Python enumeration below verifies the marking and crown facts.

Let F be free on the three generators, R=ker(F→Q), and L the relatively free class-at-most-two exponent-dividing-four quotient of R (rank 30721). Define D to be the image in L of the F-normal closure of fourth powers of all words with BAD 2-element image, including the identity. Our decision is x^4 ∉ D, where x is the good translation generator. The finite group built from a normal quotient of L with x^4 nontrivial supplies a nonmembership witness; there is no need to finish #96's much larger primal augmented rank calculation.

Here is the exact completeness argument, independent of how the certificate was found.

1. The scalar separator is a homomorphism from L to the group with elements (v,z)∈F2^173×F2 and product (v+w,z+t+ω(v,w)) where ω is bilinear. Hence associativity, exponent dividing four, and central elementary-abelian squares and commutators are immediate. The map P on original Schreier parities is surjective because the 173 unit vectors occur. Its equivariance under the three marking generators is checked on all 30721 original basis words. Thus R0=ker(P) is F-normal. On R0 every conjugated scalar separator takes values in F2 and is a homomorphism.
2. For h∈Q, the evaluation starting at h of a closed Cayley word is f(t_h r t_h^-1), since the chosen tree paths carry identity labels at root. The representative t_h can be changed by an R element without changing scalar evaluation on R0: the image of r∈R0 is central. The normalized signature is a vector consisting of offsets on the original generators after subtracting the canonical product of images of the retained unit-parity words, together with square and polar values on those retained words. On R0 its evaluation is linear in the signature. Indeed the central value of a word is the original parity pairing with offsets plus the sum of square and pair terms from collecting the projected unit-parity letters; the final canonical product is trivial. Conversely these coordinates are realized by the words e_i times the inverse canonical product, retained squares and retained commutators (all in R0). The signature thus determines, and is determined by, the restricted scalar homomorphism. Conjugation by a marked generator induces a linear transformation on this space of restricted homomorphisms. Evaluation starting at hg is that transformation of evaluation starting at h, up to conjugation in the scalar target, which is trivial on its center. Therefore the incremental orbit algorithm expanding only linearly independent signatures computes the **entire** span of all conjugates, not a sample.
3. The intersection N of the kernels of all conjugated separator maps is F-normal and equals the intersection for the 66 orbit-basis maps: first P must vanish, then all scalar values are linear combinations of basis signature values. R/N is finite of class at most two and exponent dividing four. Every actual frame word is a fourth power of a word projecting to a BAD element. The 30548 frame parities are independent and lie in ker P; their number is exactly 30721−173. The retained unit-parity words together with this frame form a basis modulo the Frattini subgroup of L. By the finite 2-group Frattini theorem they generate L. Since the frame words vanish in every basis map, the retained 173 words generate R/N.
4. For each nonidentity BAD conjugacy representative q choose a tree lift t. Write r_i=t^i r t^-i, i=0,1,2,3. In G=F/N the formula (rt)^4=r_0 r_1 r_2 r_3 t^4 is exact. In a class-two kernel the defect between the norm of rs and the product of norms of r,s is the product of the six cross commutators [t^i s t^-i,t^j r t^-j] for i<j (inverse conventions are immaterial because commutators have exponent two). This defect is bilinear on the Frattini quotient of R/N. The tests on every ordered pair of retained generators therefore make it identically trivial; the norm becomes a homomorphism and the single-generator tests make it trivial. The constant t^4 is also trivial. Hence all lifts of the representative have fourth power one; conjugacy in Q and F-normality cover every BAD q. Identity fibers have fourth power one automatically. This argument covers all lifts, not just lifts with at most two factors. The original separator evaluates x^4 to (0,1), so D≤N and x^4∉N. Consequently x^4∉D.

## Independent execution

New source `Lucchini/Research/crown_dual_agent01_audit.cjs`, immutable source commit `da2a01fcd8119ecde6c967af05dd23e0d1855589`. Unlike #93's Python word-path implementation, this JavaScript checker uses precomputed tree products from each translated root, packed BigInts, byte-table linear maps, and a separate signed Cayley graph implementation. It rechecks actual compressed inputs (including CRC in the V8 replay), not copied rank summaries. The exact run was split into root, action, orbit, frame and three disjoint batches of 22 starts each in V8; the CLI is provided for Node.js replay, not itself run from a checkout here.

* Q order 15360, Schreier rank 30721, retained dimension 173.
* 315 BAD involutions and 3600 BAD order-four elements; 6 and 15 nonidentity conjugacy classes, respectively. All enumerated by conjugation by every Q element.
* Target evaluates (0,1).
* 92163 parity-equivariance checks passed.
* 30548 genuine independent frame words, rank 30548; every word has zero projected parity.
* Exact normalized signature closure rank 66 after 141 distinct conjugate evaluations.
* All 2016168 frame evaluations (30548×66) vanish.
* All 1386 representative constants (21×66), 239778 norms (21×66×173) and 41481594 ordered mixed defects (21×66×173²) vanish. No failed or skipped basis map.
* Per-batch counts: 672056 frame evaluations, 462 constants, 79926 norms, 13827198 mixed defects. All three completed. Observed elapsed wall-clock including connector fetching/decompression: root 2943 ms, action 3179 ms, orbit 14887 ms, frame 222320 ms, batches 50034/49461/49454 ms. No measured peak RSS available.

Orbit start list in this checker’s encoding:
```
3072 3137 4352 8448 4417 8513 4436 256 12800 13568 9728 12865 13633 9793 3840 11008 2560 6144 15104 1536 5632 11073
2625 4608 8192 5376 1792 2606 11264 11520 2816 10240 7424 7936 12288 512 14080 9984 7168 7680 14848 6656 5888 1024
9216 13824 10752 2048 6912 14592 9472 13312 8704 4864 13056 768 6400 14336 11776 12032 2304 10496 1280 3584 3328 8960
```

The initial monolithic independent attempt hit an execution time limit; it was replaced by the successful separate phases above. No claim of a completed primal augmented rank or its final dimension is made.

## Implication for Lucchini 20.49

The candidate G=F/N is finite: Q finite and R/N embeds in a finite product of class-two 2-groups. Its 2-elements have order at most eight: BAD fibers have fourth power one and every good image is an involution with kernel of exponent dividing four. There is an element of order eight (x), and |G| has no odd prime powers beyond 3 and 5, both present. Thus exp(G)=120. A subgroup of exponent 120 has a 2-element of order eight, whose image is a good invertible translation in Q, and its image in SL2(4) has order divisible by 15. Since SL2(4)≅A5, that image is all SL2(4). Its intersection with the translation module is an invariant submodule containing an invertible matrix, so it contains both natural module copies: a proper submodule of V⊕V is either contained in the second copy or is a graph of an H-equivariant scalar endomorphism. This uses irreducibility over F2 and End_H(V)=F4, from transitivity on nonzero vectors and the fixed line of the stabilizer of (1,0). Hence the subgroup maps onto Q.

Q cannot be generated by two elements. For any generating pair h1,h2 of H, the evaluation of the crossed-homomorphism space contains a 3-dimensional F4 subspace of V×V: two independent coboundaries and the non-inner cocycle d([[a,b],[c,d]])=((ab)^2,(cd)^2). The cocycle identity follows directly by multiplication and ad+bc=1. It vanishes on a nonidentity diagonal torus element with no fixed vector and is nonzero on an upper transvection, so is non-inner. Evaluation at generators is injective. In the quotient of V×V by this evaluation space, dimension at most one, the coordinate pairs of the two copies of V are linearly dependent. A nonzero F4-linear combination of the two copies then sends the alleged generators into the proper graph of a crossed homomorphism in V⋊H, a contradiction. Thus no two-generator subgroup has exponent 120. This is an independently corroborated computational counterexample candidate pending formalization and independent integration review; the target is not marked solved in the proof graph.

Independent local Python geometry checks: all 3600 cocycle equations, non-inner criterion over all 16 vectors, fixed line and 2280 generating-pair evaluation spaces of size 64 passed; see companion source.

## Reproduction / handoff

From this branch, obtain the data from #93's pinned head (fetch the PR ref if necessary):
```sh
git fetch origin refs/pull/93/head
data=research/certificates/crown-exp120-v1
rev=afc05a679facc943f224a23921c60b7a416f6ddb
work=$(mktemp -d)
git show "$rev:$data/sample.dual.gz" > "$work/sample.dual.gz"
git show "$rev:$data/frame.jsonl.gz" > "$work/frame.jsonl.gz"
node Lucchini/Research/crown_dual_agent01_audit.cjs "$work/sample.dual.gz" "$work/frame.jsonl.gz" full
python3 Lucchini/Research/crown_agent01_geometry.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
Node CLI full mode recomputes rank, parity equivariance, orbit and all checks; for constrained runtimes use separate root/action/orbit/frame modes, then batch with every start listed by the orbit run, with no omissions.

Local environment has no Lean/Lake/Elan; git ls-remote failed DNS. Lean 4.36.0 and Mathlib 4.36.0 were not executed, cache/repository tests/verify.py not run. The first unresolved goal is to supply a kernel-checked certificate and connect the finite wreath and selective-crown interface (#126) to the actual data. Review #5 before integration. No Target, Result, graph, route, verification criteria or main changes; no issue closed.
