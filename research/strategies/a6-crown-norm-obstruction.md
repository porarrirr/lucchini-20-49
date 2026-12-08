# Critical complement components and the characteristic-three A6 obstruction

Refs #1, #3; graph node target, exploration. Mathematical research; paper proof plus exact finite-field calculation, not Lean-verified. Builds on the critical crown and witness localization in commit 2863e27be33b91227049643447468d09e65976fe, and the top abelian kernel augmentation argument in #15. Unlike the fixed SL2(4) investigations, this treats the other small-multiplicity boundary and gives a separate general restriction on the complement.

## 1. Setup and a component bound

Let G be finite exponent-minimal and pi:G -> Q=V^t semidirect H a generator-critical abelian crown epimorphism, with V faithful irreducible over F_p. Let D=End_H(V), r=dim_D V, s=dim_D H^1(H,V), K=ker pi, p^a the maximal p-order in G, and m=p^(a-1). We use the existing localization t+s>r, 2<=t<=r, s>0: for every maximal p-element x with pi(x)=(v,h),
    rank_D(h-1) <= r-t < s,
and its t coordinates are independent modulo cocycle evaluations. In particular every lift that is a p-element over a rank-deficient base tuple or over a pure H-element has order <=m. All p-elements in K also have order <=m. See the cited baseline for the prime-to-p witness argument. The new assertions below do not require K to be soluble for the component bound.

**Component proposition.** H has a unique minimal normal subgroup N=S_1 x ... x S_k, a direct product of nonabelian simple groups. As D-vector spaces,
    V= direct sum V_i, V_i = C_V(product_{j!=i} S_j),
where the blocks are permuted transitively by H and each has dimension d=r/k. Then
    s <= d/2,   t >= 2k.
Every maximal p-witness projects to an H-element fixing every simple component of N. If T is the induced permutation group on these k components, then T has no proper subgroup of p-power index. In particular k cannot be a nontrivial power of p; if T is soluble, p does not divide |T|.

Proof. The field D makes V absolutely irreducible: the simple F_p[H]-module has endomorphism field D and the image algebra is the full End_D(V) (density for a finite dimensional simple module). Scalar extension to an algebraic closure of D commutes with group cohomology and preserves all dimensions in question. Every nontrivial normal subgroup L of H has V^L=0 by irreducibility and faithfulness, so inflation-restriction injects H^1(H,V) into H^1(L,V)^H. A minimal normal elementary abelian p-subgroup acts trivially on any simple module in characteristic p, which is impossible; a prime-to-p abelian minimal normal subgroup has H^1=0 by averaging. Thus minimal normal subgroups are products of nonabelian simple groups. If two distinct ones existed, they would commute and intersect trivially. Restriction to their product is semisimple by modular Clifford theory. Over the algebraic closure each constituent is a tensor of simple modules of the two factors, both nontrivial (V has no invariants under either). The degree-one Kunneth formula
    H^1(A x B, U tensor T)
    = (H^1(A,U) tensor T^B) direct sum (U^A tensor H^1(B,T))
gives zero, contrary to injectivity. This proves uniqueness.

On restriction to N the simple constituents form one H-orbit by Clifford theory, so the number of nontrivial tensor factors is constant. It cannot be zero, and if it is >=2 the degree-one Kunneth formula again gives H^1(N,V)=0. Hence exactly one simple component acts nontrivially on each constituent. This gives the claimed direct decomposition into fixed spaces, which descends to D because fixed spaces are defined by linear equations over D. Each V_i is semisimple over S_i and its constituents are nontrivial. H permutes the V_i transitively. The first cohomology of N on V is the direct sum of H^1(S_i,V_i): the other simple factors act trivially and are perfect. H permutes those summands, so an invariant is determined by its first component. The Guralnick-Hoffman half-dimension bound on each nontrivial simple S_i-constituent (faithful since S_i is simple) gives s<=d/2. Nontrivial simple group modules have dimension at least 2, so t>r-s >= (k-1/2)d >=2k-1.

If h moves any block, the fixed space on a block cycle of length l>=2 has dimension at most d, so rank(h-1)>=d. This contradicts rank(h-1)<s<=d/2. Consequently the image of every maximal p-witness in T is identity. If U<T has p-power index, its preimage in G contains a maximal p-witness and, since its index is a p-power, contains a Sylow q-subgroup of G for every q!=p. It would be a proper full-exponent subgroup. This excludes U. A point stabilizer excludes k=p^j>1; a Hall p'-subgroup excludes a soluble T of order divisible by p. No claim that all multi-component H are excluded.

## 2. Low-multiplicity classification: the A6 boundary

The Guralnick-Hoffman bound s<=r/2 implies t=2 forces (r,s)=(2,1); t=3 forces either (r,s)=(3,1) or (4,2). In the latter case equality in their bound implies p=3, F*(H)=A6 and V over an algebraic closure is the four-dimensional heart of the natural permutation module. (The other equality case has dimension two, the natural module of SL2(2^f).) Reference: R. M. Guralnick and C. Hoffman, The first cohomology group and generation of simple groups, Groups and Geometries (1998), Theorem 1, https://research.birmingham.ac.uk/en/publications/the-first-cohomology-group-and-generation-of-simple-groups/ ; text https://www.academia.edu/100276312/The_First_Cohomology_Group_and_Generation_of_Simple_Groups . We use the published classification, not a new proof of it. The same A6 conclusion applies if r=4,s=2,t=4.

Here we show H=A6, not a proper almost-simple overgroup. The heart V0 over F3 is the sum-zero subspace of F3^6 modulo the constant line. Its four basis vectors are the classes of e_i-e_6 (i=1..4). For a permutation g, compute g on these vectors and reduce a sum-zero vector u to coordinates (u_1-u_5,...,u_4-u_5). The descended Gram matrix has diagonal 2, off-diagonal 1. Choosing an identification of F*(H) with A6, its representation over D is equivalent to D tensor V0: the isomorphism over the algebraic closure descends since intertwining is a system of linear equations over D and the modules are irreducible.

The exact script Lucchini/Research/a6_crown_cohomology_check.py gives:
* A6 has 360 distinct matrices and the two explicit generators reach every matrix.
* Cocycles are determined by eight coordinates of the two generator values. BFS propagates delta(hg)=delta(h)+h delta(g); constraints on every edge have rank 2. These equations are necessary and sufficient: consistency on generator edges extends to all words and hence all products. Coboundaries have rank 4, so dim H^1(A6,V0)=2.
* Enumerate all 2880 Gram similitudes over F3 by choosing columns with the required mutual dot products, and verify their conjugations of both A6 generators stay in A6. The centralizer equations have rank 15 in 16 variables, hence the centralizer over any extension field consists of scalars. Therefore these 2880 matrices induce 1440 distinct automorphisms of A6, which exhaust Aut(A6) (A6=PSL2(9), Aut=PGammaL2(9), order 1440; see https://brauer.maths.qmul.ac.uk/Atlas/v3/alt/A6/ and https://leemans.dimitri.web.ulb.be/atlaslat/).
* For each of the eight A6 cosets among those matrices, act on the two cohomology basis cocycles by (g.delta)(h)=g delta(g^-1 h g). Reduce in the six-dimensional cocycle space modulo the four coboundary basis vectors. Only the two cosets A6 and -A6 act by a scalar. Inner automorphisms act trivially on cohomology, so this tests all cosets, not only arbitrary representatives. The conclusions remain true over D by scalar extension.
* Every one of the 80 nonidentity 3-elements of A6 has rank(h-1)=2 and rank((h-1)^2)=1. No other nonidentity 3-elements occur, since permutations on six letters have 3-part order at most three.

Restriction injects H^1(H,V) into H^1(A6,V)^H. Both H^1 dimensions are 2, so H acts trivially on all of H^1(A6,V). Any h in H normalizes A6; over D its action matrix is a scalar times one of the 2880 matrices, since they realize every automorphism and the centralizer is scalar. The cohomology calculation forces that matrix to be in D^* A6. Hence every h is scalar times an element of A6. A nonidentity scalar in H would be central and would force H^1(H,V)=0: for a central c acting by lambda!=1, the cocycle identity on cg=gc implies delta(g)=(g-1)delta(c)/(lambda-1), a coboundary. Thus H=A6. Since V is irreducible over F3 as originally given, the scalar extension of V0 can have no nontrivial degree, so D=F3 (the underlying F3-space of D tensor V0 would otherwise contain a proper copy of V0).

For t=3, the rank bound gives rank(h-1)<=1; for t=4 it gives rank zero. All maximal 3-witnesses therefore project to full-rank base tuples. The 3-exponent of Q is 9 (every 3-element has H-component of order at most 3; a nonzero (h-1)^2 produces a ninth-order element). The existing exponent deficit gives a>=3.

## 3. A class-three preimage exclusion independent of abelian-lattice calculations

The following local statement uses only the stated forbidden fibers. Let pi:G -> V0^t semidirect A6, t=3 or 4, have a finite 3-group kernel K, put P=pi^-1(V0^t), and suppose class(P)<=3. Let m=3^b, b>=1. Suppose every element over a rank-deficient translation has m-th power one and every lift of a pure order-three H-element has m-th power one. (For a 3-group kernel every such lift is a 3-element.) Then every element of P has m-th power one.

Use commutator convention [x,y]=x^-1 y^-1 x y. Since P/K is abelian, gamma_2(P)<=K; the zero translation is deficient, so exp K divides m. For any a,b in a class-three group set c=[b,a], d=[c,a], e=[c,b]. Induction using b a=a b c, c a=a c d, c b=b c e gives
    (ab)^n=a^n b^n c^binom(n,2) d^binom(n,3) e^(2 binom(n,3)+binom(n,2)).
Indeed the recurrences for the three exponents on multiplying by ab are u'=u+n, v'=v+u, w'=w+binom(n,2)+n+u. At n=m=3^b, binom(m,2) is divisible by m and q=binom(m,3) is divisible by m/3. Therefore
    (ab)^m=a^m b^m [b,a,a]^q [b,a,b]^(2q).                    (1)
All weight-three commutators are central and trilinear modulo gamma_2(P) in each entry.

Take a,b,c over three distinct coordinate summands. Every one- or two-coordinate subproduct is deficient. Expand ((ab)c)^m by (1), then expand the two weight-three terms using trilinearity. The repeated-variable factors cancel by applying (1) to ac and bc, because both are deficient. Thus
    (abc)^m=([c,a,b][c,b,a])^q.                             (2)
For t=4 every triple subproduct is also deficient. Expanding (1) inductively on a product of four coordinate lifts, the only factors besides individual and pair powers are the triple expressions (2), one for every triple of coordinate positions. Each is one. Every element of P is a product of coordinate lifts (absorb K into one), so this proves the claim for t=4.

For t=3, define B(v1,v2,v3) to be (abc)^m for lifts in the three coordinate preimages. Formula (2) is trilinear in the lifts, and unchanged upon replacing any input by its product with an element of K: the extra triple with that K-entry evaluates to the power of a deficient product, hence is one. It follows that B is well-defined and separately F3-linear on V0, with values in
    L=gamma_3(P)^(m/3)
(the subgroup of all m/3-th powers in gamma_3(P)). This is an elementary abelian characteristic subgroup of P because gamma_3(P)<=K is central and has exponent dividing m. B vanishes on dependent tuples and is therefore alternating, yielding an H-equivariant linear map
    F: exterior^3_F3 V0 -> L.
Conjugation by lifts of H makes L an H-module because P centralizes gamma_3(P). This requires no split complement in G. Since A6 is perfect, its determinant character is trivial; hence exterior^3 V0 is isomorphic to V0^*, irreducible.

Now choose a pure h in A6 of order three and a lift y. Its m-th power is one by the hypothesis, and y^3 lies in K<=P, so its conjugation action alpha on gamma_3(P) has alpha^3=1. For every z in gamma_3(P), zy is another lift of h, so
    1=(zy)^m=(z alpha(z) alpha^2(z))^(m/3).
Thus (1+h+h^2)L=0, or (h-1)^2 L=0 in characteristic three. But the squared-rank calculation shows (h-1)^2 is nonzero on V0 and therefore on V0^* (inverse transpose has the same nilpotent index). Any nonzero F would be injective by irreducibility, contradicting this norm identity. Hence F=0, all translation lifts have m-th power one, proving the local statement.

Consequences:
* No exponent-minimal extension over this A6 crown by a 3-group kernel with class(P)<=3 is possible, for any maximal 3-order. The conclusion depends on the whole base preimage having class <=3, not just K.
* For an arbitrary 3-group kernel, pass to G/gamma_4(P). This is still an extension over Q, since gamma_4(P)<=K, and the forbidden-fiber bounds are inherited. Applying the local result shows x^m in gamma_4(P) for every maximal 3-witness x. In particular class(P)>=4. No bound on higher class is asserted.

## 4. Exclude all abelian kernels, even of mixed order; force witnesses into K'

Allow arbitrary finite K again. Let A be the 3-primary component of K/[K,K]; its exponent divides m=3^b. Let M=A/A[3^(b-1)], and N the kernel of K->M, characteristic in K. Suppose a maximal 3-witness x has x^3 surviving in M. In G/N the base preimage Pbar is a 3-group with elementary abelian kernel M and quotient V0^t. Every p-element in a quotient has a p-element lift (take the p-part of a lift and adjust its exponent modulo the order of the image). For each deficient translation or pure order-three H-element, every lift in G/N has cube one: a 3-element lift in G has order <=m, and its cube belongs to K with order dividing m/3, so dies in M. But x maps to an element of order nine, since its cube survives.

Conjugation on M factors through Q. For deficient w in W=V0^t, write X_w=w-1 acting on M. Comparing cubes of a lift and its product by any element of M gives X_w^2=0. If u,v are each in one coordinate summand, u,v,u+v are all deficient since t>=3. Their actions commute, X_{u+v}=X_u+X_v+X_u X_v, and squaring with X_u^2=X_v^2=0 gives 2 X_u X_v=0. Thus X_u X_v=0. The W-augmentation ideal I on M is generated by the coordinate generators X_u, so I^2 M=0. Since Pbar/M is abelian, gamma_2(Pbar)<=M and gamma_4(Pbar)<=I^2 M=0. Apply Section 3 with m'=3 to G/N: no translation lift can have order nine. Contradiction.

Consequently x^3 dies in the top elementary quotient of K_ab for every maximal witness, equivalently x^m lies in [K,K] (x^m is a 3-element and its image in A is trivial). In particular K cannot be abelian, regardless of its other prime divisors. This result extends the t=p boundary argument of #15 specifically to the unsaturated A6 case: the essential new ingredient is that the exterior-cube module is the nonquadratic dual of the natural heart, whereas all pure H-element norms annihilate the potential witness layer.

## 5. Remaining obligations and reproducibility

The classification uses published crown reduction and Guralnick-Hoffman equality, modular Clifford theory, inflation-restriction, Kunneth and the elementary Aut(A6) description; these are explicitly not new formalized theorems. The A6 complement and class-three exclusions do not settle arbitrary higher-class nonabelian 3-kernels or other crowns (including all the existing SL2(4) nonabelian residual tests). First unresolved obligation for this branch: exclude a maximal 3-witness top power in gamma_4(P) intersect K' for higher-class 3-kernels; for arbitrary soluble mixed kernels also control the odd/prime-to-3 Frattini quotient. Component bound can be combined with the previous crown class restrictions but does not select a complete route.

Python 3.13.5 exact arithmetic: 360 heart matrices, 720 generator edges, rank-two cocycle constraints, rank-four coboundary space, 729 cocycles, 2880 similitudes, eight coset action calculations, rank-15 centralizer equations, 80 order-three ranks and squared ranks. All passed. This is not a GAP group-library search, an enumeration of extensions, or Lean verification. Proof and computations require independent review. Lean/Lake/Elan/GAP unavailable, git ls-remote failed DNS. Repository cache, unit suite and verify.py not run. No formal declaration or graph edge, no changes to Target, Result, STATUS, active_route, or verification files.

Next in configured checkout:
    python3 Lucchini/Research/a6_crown_cohomology_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Formalization start: class-three collection formula (1) and norm annihilation on gamma_3(P)^(m/3), followed by the exact finite A6 matrix statements. No issue closed; no claim of full proof or counterexample.
