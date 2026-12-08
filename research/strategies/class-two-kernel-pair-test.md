# A finite quadratic test for class-two kernels

Scope: [#3](https://github.com/porarrirr/lucchini-20-49/issues/3), following the
abelian-kernel calculations in PRs [#38](https://github.com/porarrirr/lucchini-20-49/pull/38),
[#43](https://github.com/porarrirr/lucchini-20-49/pull/43) and
[#45](https://github.com/porarrirr/lucchini-20-49/pull/45). Here **only the
kernel** is assumed class at most two. The preimage of the crown base need
not be class two. No claim of a computed global elimination follows.

## Pair compression

Let `G -> Q` be surjective with finite kernel `K` of class at most two,
and let `S` generate `K`. For `q in Q` and `m` a multiple of its order,
choose any lift `t`. Then every lift of `q` has m-th power one if and only if

    t^m = (s_i t)^m = (s_i s_j t)^m = 1      (all ordered i,j).

To prove this, write `alpha(u) = t u t^-1` and
`f(u) = (u t)^m t^-m = product_{i=0}^{m-1} alpha^i(u)`
with factors in increasing order. With convention `[a,b]=a b a^-1 b^-1`,
collecting the u factors to the left in `f(uv)` gives

    f(uv) = f(u) f(v) D(u,v),
    D(u,v) = product_{0 <= i < j < m} [alpha^i(v), alpha^j(u)].

The sign in this formula is fixed by `ab=[a,b]ba`. All commutators lie in
the central subgroup `[K,K]` of K (not assumed central in G), and each
commutator is multiplicative in each variable, so D has both properties.
The pair tests give D(s_i,s_j)=1. Multiplicativity gives D=1 on K x K, and
f=1 follows because it is then a homomorphism trivial on generators. Even
a positive-word induction works, since inverses of the finite-order
generators are positive powers. Lean verifies this positive-word
interpolation as `Lucchini.pair_test_list`. The group collection proof and
application here are paper arguments.

This is quadratic in the size of a kernel generating set rather than
proportional to the number of kernel elements. One only needs a
representative per forbidden Q-conjugacy class, since the condition
"every lift has m-th power one" is invariant under conjugacy.

## The nonabelian universal test

Fix Q, m, and a conjugacy-invariant set B of forbidden elements with orders
dividing m. Let F be a free group on d generators, with fixed epimorphism
F -> Q and kernel R with Schreier free basis r_1,...,r_n. Fix a lift t_q in
F of each representative q in B. Put

    U = F / normal_closure_F(
          gamma_3(R), {r^4 : r in R},
          {t_q^m, (r_i t_q)^m, (r_i r_j t_q)^m : all q,i,j}).

This is finite. Before the forbidden relations the kernel is the free
class-two exponent-four group on n letters: each element collects
uniquely as `product r_i^a_i product_{i<j} [r_i,r_j]^b_ij` with
a_i modulo 4 and b_ij modulo 2. Indeed, commutators are central, and
`(ab)^4 = a^4 b^4 [b,a]^6` gives their order dividing two (also
`[a^4,b]=[a,b]^4=1`). Uniqueness is witnessed by pairs
`(a,b) in (Z/4)^n x (F_2)^{n choose 2}` with product
`(a,b)(c,d)=(a+c,b+d+omega(a,c))`, where the (i,j) coordinate of
omega is `(a_j mod 2)(c_i mod 2)` for i<j. Associativity follows from
bilinearity; this group has exponent dividing four and the coordinate
generators generate it. Thus an exact order bound for U is
`|Q| * 4^n * 2^(n choose 2)`.

Every d-generator F-marked extension over the fixed epimorphism whose
kernel has class at most two and exponent dividing four, and kills the
m-th power of every lift of B, is a quotient of U over Q. Conversely
U itself satisfies those conditions by the pair test. Consequently for
each candidate preimage w of an element of Q of order dividing m,
the test `w^m != 1 in U` is exact for the existence of a surviving
marked witness in this class. This is not sufficient by itself for
a counterexample to Lucchini: in particular one must account for
all 2-generated subgroups and their other prime exponents.

To test whether some lift of a specified q survives, take
`w, r_i w, r_i r_j w`: if all tested m-th powers vanish, the whole
coset vanishes. Membership in the normal closure can be performed
inside the free class-two exponent-four kernel, not by enumerating U.
Take conjugates of the displayed forbidden words by representatives of
F/R and add their commutators with each r_i. This is enough: conjugation
by R changes a word only by a central commutator, all such commutators
are products of the listed ones, and the set of F-conjugates is thus
accounted for. First solve the abelian projection on (Z/4)^n. Only the
central residual in the exterior square must then be checked.

For clarity, an exact central-residual algorithm is as follows. Let
h_1,...,h_l be the finite list of forbidden words and their Q-conjugates;
let C be the F2-span of the listed central commutators with basis
elements. In particular [h_i,h_j] lies in C. Form the integer lattice

    L = { (a_i) in Z^l : sum_i a_i * ab(h_i) = 0 in (Z/4)^n }.

The ordered product `prod_i h_i^a_i`, for vectors in L, is central and
is a homomorphism modulo C because cross-commutators lie in C.
Therefore it suffices to lift a Z-basis of L, not all solutions.
For a target y first solve for a with ab(h^a)=ab(y). If impossible,
y survives; otherwise test whether `y (prod_i h_i^a_i)^-1` lies in the
F2-span of C and the lifted lattice basis. This gives a direct
membership algorithm without enumerating the large group. For the
fixed SL2(4) crown of size 15360, a free rank-three marking gives n=30721;
the exterior-square dimension 471874560 rules out a dense implementation.
This is a sizing bound, not a runtime measurement.

## A smaller necessary obstruction on the commutator module

Suppose `exp(K) | 4`, put V=K/Z(K), C=[K,K], and write
`b: wedge^2_F2 V -> C` for the commutator map. Both V and C are
elementary abelian (all squares in K are central); inner conjugation
by K acts trivially, so V and C are Q-modules and b is Q-equivariant.
For m=4 the mixed defects above are exactly b applied to

    sum_{0 <= i < j < 4} (q^i v) wedge (q^j u).

Thus the span of these vectors for forbidden q and generator basis
vectors u,v must lie in ker(b). The span is Q-invariant when all
forbidden q are included, or by taking the Q-span of rows for conjugacy
representatives. No unknown lift or cocycle appears in this condition.
If q^2 acts trivially on V, collection modulo 2 simplifies this row to

    ((1+q)v) wedge ((1+q)u).

In particular for a forbidden involution `(1+q)V` is totally isotropic
for b. This condition is necessary, not sufficient: the constant and
single-generator terms are still needed.

## Explicit limit and reproduction

The baseline and generator tests alone do not imply the pair tests,
even at m=4 and with the image of t an involution. Take
`K = D8 x D8` (D8 of order eight), and let the generator t of C4 swap
the two factors. First using the extension by C4 gives t order four
in the quotient. For an example with t mapping to an involution,
enlarge the kernel to `K' = K x <t^2>` and map onto C2. K' still has
class two and exponent four. For generators take a reflection pair
a,b in each factor and t^2. For each generator s, (st)^4=1, but
for s=(a,1), u=(1,b) one has `(su t)^4=((ab)^2,(ba)^2)` nontrivial.

Run `python3 Lucchini/Research/class_two_pair_check.py` for exact checks
of the defect identities on all kernel elements/pairs in this example,
including the mixed-term expression in the involution case. This is
not a search over groups of any claimed global coverage.

Next: instantiate the central residual on the fixed SL2(4) crown,
starting with a specified small V and sparse presentation of its
commutator rows. Existing abelian computations motivate checking the
surviving fourth power wholly in [K,K]; they do not decide it.

The same script checks two concrete module choices for V, inflated from
SL2(4), with C trivial of dimension one: the natural F4 module viewed
over F2 and the four-dimensional deleted permutation module on the five
projective points. Each 2-element of SL2(4) is identity or an involution.
The forbidden crown elements with nontrivial H component impose **all**
15 involution tests, since the embedded involutions of H lie in a
proper subgroup of index 256. The translations act trivially here.
Enumerating all 64 alternating forms in each case gives respectively
4 and 2 invariant forms including zero, and no further reduction after
the mixed rows. This rules out an attempted shortcut using mixed rows
alone in these modules, but constructs no extension. One must keep the
single-generator and constant terms and their central residuals.

### Reuse the abelian calculation before allocating the exterior square

Let A be the kernel's abelianization before imposing the forbidden
relations and L0 the abelian span of those relations and their
Q-conjugates. In a class-two exponent-four candidate, the commutator
pairing already factors through

    V_eff = A / (2A + L0).

Indeed all commutators with the lifted forbidden relators are killed,
so their mod-2 images are in the radical; squares are there too.
Equivalently V_eff is the Frattini quotient of the kernel in U.
Pair relators add no new rows to L0: modulo the commutator subgroup
their values are sums of the two single-generator values minus the
constant. Compute V_eff using only the abelian calculation, project
to its exterior square, then add the mixed rows. This is safe even
when the forbidden constant and single relations still have nontrivial
central residuals, which must not be dropped.

As a concrete sizing benchmark, the abelian local Sylow result of
[#45](https://github.com/porarrirr/lucchini-20-49/pull/45) reports
C4^6 x C2^351 with its stated marking and forbidden set. For that
same local setup the nonabelian commutator calculation therefore has
at most 357*356/2 = 63546 dimensions before the mixed rows (rather
than 5121*5120/2). This is conditional on the reported abelian
calculation and says nothing by itself about extending the Sylow
solution to Q. Reusing an abelian result requires matching the
marking and forbidden set exactly.
