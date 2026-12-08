# Compress central-derived exponent-four crown kernels to an 83-dimensional relation module

Refs #3, #1 (graph node target, exploration), #18, #48, #54, #72, #80–#82, #90, #93. Primary role: mathematical research. New paper argument and exact finite binary calculations, not Lean verified. The fixed target and active route are unchanged.

## 1. Exact scope and statement

Let D=F4, H=SL2(D), W=M2(D) additively, with H acting by left multiplication, and Q=W semidirect H. GOOD elements are the invertible matrices in W; BAD elements are all other 2-elements of Q, including 1. A selective extension means a finite epimorphism pi:G->Q with a 2-group kernel K, all lifts of BAD elements having fourth power 1, and some lift x of a GOOD element having x^4!=1. In particular exp(K)|4, and x has order 8. In this note impose the additional hypothesis that K has class at most two and K' <= Z(G).

**Claim.** If such an extension exists, one of minimum order has |Z(K)| <= 2^27 and |K/Z(K)| <= 2^70; consequently |K| <= 2^97 and |G| <= 15*2^107. In the nonabelian case K'=C2, the center has at most one cyclic factor of order 4, and K/Z(K) is a nondegenerate alternating quotient of a particular explicit 83-dimensional binary H-module A. The space of H-invariant alternating forms on A has dimension exactly 81 and maximum rank exactly 70. Thus there are at most 2^81 possible pulled-back commutator forms before the remaining group-extension conditions are imposed.

This is an upper bound and a structural finite decision reduction for a *least-order* example in this subclass, not a lower bound on arbitrary kernels or a proof of existence. It treats maximal 2-order 8, not 16 or higher. The #18 selective criterion would turn any surviving extension into a counterexample to 20.49. The argument below does not require the prior abelian exclusion, although that exclusion rules out the abelian case if independently confirmed. The new delta is the small relative relation module, its exact form-space computation, the socle/head rank defect, and their combination with the center detector of #48.

## 2. Minimality, central commutator and W action

Choose G of minimum order among all extensions satisfying these hypotheses (including the abelian case) and put t=x^4. Then t is a nonidentity involution of K. For every nontrivial G-normal subgroup N <= K, necessarily t lies in N: otherwise G/N is smaller and retains all selective conditions. If K' is nontrivial, this forces K'=<t>, since all subgroups of K' are normal in G by centrality. In particular t is central in G.

For any class-two exponent-four group, collection of (ab)^4 gives [b,a]^6=1, whereas [b,a]^4=1; hence commutators have exponent two, squares are central, and V=K/Z(K) is an elementary abelian group. In the nonabelian minimum case commutation defines a nondegenerate alternating binary form b:V x V -> <t> identified with F2. G acts by isometries and the action on V factors through Q.

Here is the mixed norm argument (cf. #81). If q is BAD of order 4 and y lifts it, write alpha for conjugation by y. The identity (ky)^4=1 says k alpha(k) alpha^2(k) alpha^3(k)=1 (since y^4=1). Compare the same identity for kl with the two separate identities for k,l. Moving the alpha^i(l) past later alpha^j(k) gives in central commutators

    sum_(0<=i<j<=3) b(alpha^i l,alpha^j k)
      = b(l,(alpha+alpha^3)k) = 0.

Nondegeneracy and invertibility of alpha imply alpha^2 acts trivially on V. Every nonzero rank-one w in W is the square of a BAD order-four element: choose a nonidentity transvection h whose image and kernel of h-1 are the image line of w, and solve (h-1)v=w. Thus W centralizes V. Moreover, in G/Z(K) the preimage of W is a central elementary-abelian extension of W by V. The square of a lift of w is independent of the lift, because V is central there and has exponent two. For every rank-one w this square is zero, by lifting the BAD q of order four and squaring its lift twice.

For completeness a minimal extension is also a Frattini cover and is perfect. For a lift g of a rank-one translation, conjugation by g on K has central deviation: g^-1 k g=k z for z in Z(K). Collection gives (gk)^4=g^4 z^2 since g^2 is in K and k^2 is central. Both fourth powers are 1, so z^2=1. The class of automorphisms with deviations in Omega_1(Z(K)) is closed under composition, and includes inner automorphisms by the commutator exponent bound. Rank-one translations generate W, so the same deviation property holds for all lifts over W. Thus all fourth powers in each W fiber coincide. This argument applies also to abelian K (V=0). Every subgroup surjecting onto Q therefore contains a GOOD fourth-power witness and still satisfies the hypotheses, and minimality forces it to be G. Equivalently K<=Phi(G). Since Q is perfect (H is perfect and [W,H]=W), G' surjects onto Q, hence G'=G. This part overlaps #82's lift rigidity and is used as an additional check, not a new exclusion.

## 3. The 83-dimensional relative relation module

Use the normalized relative free cover from #18:

    F = <x,y,z | y^3=z^5=1> = Z * C3 * C5,
    rho:F->Q, x |-> (I,1), y |-> (0,h3), z |-> (0,h5),
    h3=(0,1;1,1), h5=(0,1;1,alpha), alpha^2+alpha+1=0.

A multiplicity-coordinate automorphism normalizes the GOOD witness to I. Lifts of the two specified odd-order elements can be chosen of orders 3 and 5 by taking suitable powers in their cyclic preimages. The three images generate Q, as the companion BFS checks, so the subgroup they generate in G is selective and equals G by minimality. Thus F surjects onto G with the displayed rho.

Put R=ker rho, F_W=rho^-1(W), F0=C3*C5 and T=ker(F0->H). Kurosh subgroup theorem (or the relative Schreier graph) gives

    F_W = T * (*_(h in H) <x_h>),   x_h=p_h x p_h^-1,

where p_h is a representative in F0. T is torsion-free free of rank 29: the index is 60 and Euler characteristic of F0 is 1/3+1/5-1=-7/15. Hence F_W is free of rank 89. The x_h map to the invertible matrix h, and T maps to zero in W.

Set A0=R/[F_W,R]R^2. It is the central elementary-abelian relation kernel of the map F_W->W. To compute it, take a free basis of F_W whose first eight images form a binary basis of W and whose remaining 81 images vanish; Nielsen operations implementing binary row operations suffice. The kernel is normally generated by eight basis squares, 28 commutators of distinct first-eight generators, and the 81 remaining basis elements. These are independent in A0: take the central extension of F2^8 by a binary space with these 117 coordinates, with the usual upper-triangular bilinear collection cocycle (diagonal coordinates v_i w_i, off-diagonal v_j w_i for i<j), and independent central elements for the last 81 generators. The resulting group receives the free basis and realizes all 117 central coordinates. In particular the span of all lift squares is the 36-dimensional universal quadratic space with coordinates (w_i, w_i w_j for i<j).

Let A be the quotient of A0 by all square classes over rank-one w. The exact rank of these vectors is 34: the companion script enumerates all 256 matrices and computes rank 34 on the singular matrices; the whole square span has rank 36. Thus dim A=117-34=83. The remaining square span Delta is two-dimensional, and identifies with D additively via determinant (the determinant is binary quadratic, vanishes on rank-one vectors and has image all of D). By Section 2 there is a surjection of H-modules A->V.

We need the H action rather than just the dimension. Define B=ker(F2[H]->W), where the regular basis e_h maps to h; dim B=52. Let L=T/[T,T]T^2, dim L=29, with conjugation action of H through F0. Abelianization of F_W modulo squares identifies the quotient A/Delta with B direct sum L: the 36 square/commutator coordinates are precisely the kernel of the relation-to-abelianization map, and the 81 remaining coordinates are its image. H permutes x_h modulo conjugation by elements of T, which are central in F_W/[F_W,R]R^2; on T it acts by conjugation. This yields the stated H actions.

The extension by Delta splits H-equivariantly. Indeed form the group D0=W x D with product

    (u,c)(v,d)=(u+v,c+d+det(col_1(u),col_2(v))).

The bilinear cocycle makes this associative, the H action by left multiplication on W fixes the second coordinate, and (u,c)^2=(0,det(u)). Map x_h to (h,0) and T to 1. Conjugation by F0 permutes these images as above; all rank-one squares vanish, so on A this induces an H-map to D that restricts to the determinant isomorphism on Delta. Consequently

    A = D_triv direct sum B direct sum L

as binary H-modules. This proves the exact module model used by the program.

For L use the H Cayley graph with y,z edges h->h*h3,h->h*h5. Its binary cycle space has dimension 120-59=61. Quotient by the 20 disjoint y-cycles of length 3 and the 12 disjoint z-cycles of length 5 (independent since their supports are disjoint). The quotient has dimension 29 and is the first homology over F2 of the H-cover of the presentation complex of F0, hence L. The H action is left translation of vertices and edges. The script builds bases of B and L by exact elimination, then the two H generator matrices on A.

## 4. Exact alternating form space and rank defect

Pulling b back along A->V gives an H-invariant alternating form on A, and V is the quotient by its radical. There are binom(83,2)=3403 binary coefficients. For each pair of basis vectors and each of the two H generators, invariance is one homogeneous binary equation. Exact rank is 3322, leaving dimension 81. The companion computation reconstructs all 81 independent solutions by back substitution and checks reduced equations. The intersection of all their radicals is zero, so an approach seeking a universal common radical alone fails. This does not establish any group extension.

There is a stronger rank defect than the trivial parity bound. Let S be the natural two-dimensional D-module, regarded as a binary 4-dimensional H-module. It is simple by transitivity on nonzero vectors, and self-dual by the nondegenerate invariant trace-determinant pairing. Its endomorphism ring has binary dimension two (also exactly checked by the script). The calculation of Hom by binary equations M*g_source = g_target*M gives

    dim Hom_H(S,A)=8,   dim Hom_H(A,S)=2.

Thus the S-isotypic socle of A contains four copies of S, whereas that of A* contains just one. Any invariant bilinear form determines an H-map A->A*. Restricted to this socle, the kernel has dimension at least 3*4=12. The rank is at most 83-12=71; alternating rank is even, so at most 70. No full classification of simple modules is needed. The companion script additionally checks the trivial and five-point augmentation modules and exhibits a concrete rank-70 invariant form by deterministic seeded search, checking every generator invariance equation directly. Therefore this bound is sharp for invariant alternating forms on A alone, not necessarily for selective extensions.

In the nonabelian minimum case, |K/Z(K)|=2^rank(b) <= 2^70. In the abelian case the same bound holds trivially.

## 5. Small center detector

Let Z=Z(K), written additively. Conjugation on Z factors through Q. For any BAD q with lift y, comparing (zy)^4 and y^4 shows that N_q=1+q+q^2+q^3 annihilates Z. For BAD involutions this gives 2(q-1)=0 on Z. Since BAD involutions generate Q (rank-one matrices generate W and involutions generate the simple H), the same holds for all q. In the abelian K case t=2x^2 belongs to 2Z and is therefore Q-fixed. In the nonabelian case t is already central by minimality.

Put R4=(Z/4)[Q]/(N_q:q BAD), a two-sided quotient, and R2=R4/2R4. By the same involution argument 2(q-1)=0 in R4 itself, and augmentation to Z/4 survives because norms have augmentation zero. Thus 2R4 has order 2 and all elements of its augmentation ideal have order at most 2.

For explicit reproducibility the companion script independently repeats the small norm-ring calculation of #48. For u,v in the same image-line subspace, (u-1)(v-1) is in the ideal: choose q of order four with square u and q'=v q; q' has the same square, and N_(q')-N_q=(1+u)(v-1)q. The two row subspaces have square-zero augmentation differences, and differences within a row are binary linear. Mixed products are symmetric and D-balanced by applying the same-line relation to the row graphs (a,lambda a). Thus the W quotient has dimension at most 1+8+6=15, spanned by the constant, the binary row coordinates, and the symmetric tensor square over D. The explicit coordinates (1;a,b,c,d;ac,ad+bc,bd) on (a,b;c,d), 15 binary entries, realize this dimension. Tensor with H gives 900 coordinates. The script checks all same-line products, unit-coordinate basis expressions, and left/right generator translations for all 15360 elements. It then inserts every BAD norm and closes under both-sided generator multiplication. The result has dim R2=82. For g=h5 and e=1+g+g^2+g^3+g^4, an idempotent, the right ideal eR2 has dimension 26 by rank increment. Since e has augmentation one and 2R4 has order two, 2eR4 has order two. Idempotency gives reduction eR4/2eR4=eR2, so |eR4|=2^27.

Choose an additive character lambda:Z->Z/4 with lambda(t)=2 (every nonzero involution in a finite abelian exponent-four group is detected by such a character). Define

    j:Z -> Hom_Z(eR4,Z/4),   j(z)(u)=lambda(u z).

This is Q-equivariant for the action (q f)(u)=f(u q); j(t)(e)=lambda(5t)=2. The kernel is a G-normal subgroup of K not containing t. Minimality makes j injective. The target additive character group has order |eR4|=2^27, proving the center bound. In particular 2Z is central in G and has dimension at most one: otherwise a nontrivial subgroup of 2Z would miss t. So Z is elementary or C4 times an elementary abelian group. The combined kernel bound is 2^(27+70)=2^97.

## 6. Verification, limitations, next goal

Run:

    python3 Lucchini/Research/central_derived_schreier_rank_check.py

Python 3.13.5: exact run passed, 2.54 s, peak 102940 KiB. Output includes 75 nonzero rank-one square images, 1200 same-line coordinate checks, 3916 BAD / 3600 order-four / 180 GOOD elements, norm quotient dimensions 82/26, relative module dimensions 89/83, alternating equation rank 3322 / nullity 81, common radical dimension zero, invariant rank-70 witness and forced radical dimension 12. Source Git blob f8550ff1679b45400b11cafe8372e5fbc897c032 matches the executed source. No GAP group-library enumeration or global extension search. Exact binary arithmetic, not a Lean theorem. The seeded search is used only for an exhibited form of rank 70, not for the upper bound, which follows from the exact Hom ranks.

First remaining mathematical obligation: impose the square-map compatibility, center action, extension cocycle and every BAD fourth-power constraint on the 81-dimensional invariant-form family, not just its bilinear invariance. #93's central-residual approach is complementary. A nonzero invariant form alone does not give a selective extension; the group-size bound is not a practical exhaustive enumeration. The exponent-16 and noncentral-derived class-two cases, higher kernel classes and other crowns remain outside this result.

First formal goal: mixed norm identity for class-two exponent-four kernels; then prove the relative relation-module decomposition and replay exact binary ranks. Lean/Lake/Elan/GAP unavailable; git ls-remote failed with DNS resolution error for github.com. Cache, repository unit tests, verifier and Lean formalization **not run**. Independent mathematical/code review #5 required. Next commands on a configured checkout:

    python3 Lucchini/Research/central_derived_schreier_rank_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal graph declaration or linked dependency asserted. No changes to Target, Result, graph, STATUS, selected route, or verifier. Do not close #1 or #3.
