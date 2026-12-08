# Sylow augmentation depth and relative power deletion

Refs #3, #1 (target, exploration), #23, #48, #54, #72. Primary role mathematical research. Paper proof candidate and exact finite computation, not Lean-verified. No route or graph changes.

## Setting and results

Let D=F_(2^f), f>=1, Q=W semidirect SL2(D), W=M2(D) additive with left multiplication. Good quotient elements are full-rank translations; BAD means every other 2-element (including 1). Let G -> Q be a finite extension with normal 2-kernel K, all BAD lifts having fourth power 1. Thus K has exponent dividing 4. Let P be a Sylow 2-subgroup of G, with image S=W semidirect U, U the upper unipotent group after conjugation. Set L_0=K, L_(i+1)=[L_i,P] (normal subgroups of P). Let J_S be the image of the augmentation ideal of F2[S] in the global norm ring R=F2[Q]/(1+q+q²+q³ : q BAD).

1. For every f, J_S^d R=0 with d=max(4,f+2). The same bound holds over Z/4. Consequently if K has nilpotency class c then L_(dc)=1 and class(P)<=dc+2.
2. For f=2, exact dimensions of J_S^i R are 82,67,33,2,0. The universal mixed commutator tensor quotient has dimension 224 with diagonal S augmentation filtration dimensions 224,122,51,0. In particular for a class-two K, L_4<=K', L_7=1, and class(P)<=9.
3. For every f, every x in P whose image is good, and every k in L_r, the relative power defect (kx)^4 x^(-4) belongs to L_(r+f+3). For f=2 and class-two K, all fourth powers on P therefore factor as a function P/L_2 -> P; all good lift differences lie in [K',P], and for k in L_1 they lie in [K',P,P]. This is a function, not a homomorphism. If some good lift has order eight, its fourth power lies in gamma_5(P) by #23, so the function has image in gamma_5(P).

None of these results decides the unrestricted central residual membership or 20.49.

## A general characteristic-two Sylow algebra identity

Use row vectors r,s in D² and denote the group-ring differences of the upper and lower row translations by A(r), B(s), and of the upper unipotent h(a) by T(a), where a in D. Same-image-line products of two translation differences are zero in R. Indeed choose a transvection h fixing the line L and q=(w,h) with q²=u in U_L; each v in U_L commutes with q, and (vq)²=u. Subtracting the two BAD norms gives (1+u)(v-1)q=0, hence (u-1)(v-1)=0 in characteristic two. This is valid over every D and all u,v in the line subspace. Thus A(r)A(s)=B(r)B(s)=0, and all W differences commute. Also T(a) commutes with A(r), and the T(a) commute with one another and square to zero.

For a nonzero a choose the BAD element q=b(s)h(a), where b(s) is the lower translation. Then q² is the upper translation a*s. Its norm is (1+q²)(1+q). Right multiply the norm relation by h(a) to obtain

    A(as)T(a)=A(as)B(s).

Consequently for any a nonzero and all r,s,

    A(r)B(s)T(a)=A(r)T(a)B(s)=0.

The first equality follows because conjugation of the lower translation by h(a) changes it by an upper translation, whose augmentation product with A(r) vanishes; the second follows from A(r)T(a)=A(r)B(a^-1*r) and B-products being zero. Expanding h(a)b(s)=a(as)b(s)h(a), with a(as) denoting the upper translation (not the field coefficient), and using these equalities, yields the exact identity

    T(a)B(s)=B(s)T(a)+A(as).

It holds also at a=0.

Choose an F2-basis of D and of D² to generate U and each row. Give T and B letters weight 1 and A letters weight 2. Commute T past B with the displayed identity: each resulting term has unchanged weight, with the correction replacing two letters by a single weight-two A. A letters commute with everything. Collect the B letters (two B's give zero), A letters (two A's give zero), and the f commuting square-zero basis T letters (a repeated letter gives zero). If A is present, at most one B or one T can accompany it, and in the latter case rewrite A*T as A*B; any further letter gives zero. All surviving collected words therefore have weight at most max(3,f+1). Products of d=max(4,f+2) augmentation generator differences have weight at least d and vanish. For arbitrary elements of S, expand g-1 as sums of positive generator-difference words; all have positive weight. This proves J_S^d R=0, not only for W differences.

For the Z/4 ring, a BAD involution q gives 2(q-1)=0; BAD involutions generate Q (the elementary rank-one translations and the transvections generate it). Hence the ring has additive decomposition into a Z/4 augmentation summand and a 2-torsion augmentation ideal; modulo 2 reduction is injective on that ideal. More precisely quotient first by twice the augmentation ideal, and then by the BAD norm ideal, which has augmentation zero. Thus every vanishing augmentation product above lifts to Z/4.

Every abelian lower central section gamma_i(K)/gamma_(i+1)(K) is a Q-module of exponent dividing 4, since inner K action on it is trivial. Collecting (ky)^4 y^-4 in that section gives precisely the BAD norm, so it is a module over the Z/4 norm ring. Its d-fold S augmentation is zero. Inducting on the c lower central layers gives L_(dc)=1. Since S has class two, gamma_3(P)<=K, hence gamma_(dc+3)(P)=1 as asserted.

## Fixed F4 exact computation

The binary quotient by all same-line relations has W coordinate map (1;a,b,c,d;ac,ad+bc,bd) for matrix rows (a,b),(c,d). This follows from square-zero same-row differences, their F2-additivity, and symmetry and D-balancing of the upper-lower products obtained from line graphs (r,zr). These products are parametrized by the symmetric square of D². The dimension is at most 15, and the 15 basis expressions checked in the script map to independent units, proving equality. Tensor with the 60 elements of H gives 900 coordinates. The script verifies every generator action on all Q elements, then adds all 3916 BAD norms and closes under left and right Q generators. It obtains the 82-dimensional norm ring (as in #48). Iterating left multiplication by the ten Sylow generator differences on a basis gives the filtration dimensions 82,67,33,2,0. It also obtains dim J_W² R=2 and the filtration of R/J_W² R as 80,65,31,0.

For class-two K set V=K/Z(K), C=K'. Both are elementary abelian, and the commutator is a Q-equivariant bilinear pairing b:V x V -> C. Norms on V and C vanish. For each BAD q the mixed relation from #54 is sum_(i<j) b(q^i v,q^j u)=0; the C norm gives sum_i b(q^i v,q^i u)=0. Form the quotient E of R tensor R by the span of the corresponding tensor rows and all their independent right translates. Every map a tensor d -> b(av,du) factors through E. The diagonal left Q action preserves the row space: a simultaneous left multiplication by g is a conjugate BAD relation followed by right multiplication of both slots by g. It follows that each diagonal augmentation product evaluated on arbitrary b(v,u) factors through the corresponding product acting on E. The exact computation gives E dimension 224 (rank 6500) and J_S filtration 224,122,51,0. The maps need not be Q-linear for fixed v,u; the diagonal action is used before evaluating, which is sufficient. Since all b(v,u) span C, J_S³ C=0. Together with J_S^4(K/C)=0 this yields L_4<=C, L_7=1 and class(P)<=9.

## Relative isolated-deletion lemma

Strengthen the weighted absolute deletion lemma of #23. Let F be free on distinguished letters k, x_1,...,x_n, let z be killed by each single-letter deletion endomorphism, and evaluate k in L_r and x_i in gamma_(w_i)(P) with positive integer w_i. Then z evaluates into L_(r+sum_i w_i).

Proof: the standard normal-subgroup commutator bound [L_i,gamma_j(P)]<=L_(i+j) follows from induction using the three-subgroup lemma. In the free group's successive lower central quotients the product of the commuting operators (1-delete_i) fixes the class of z and kills simple commutators omitting any letter. At each degree replace the residual by a product of simple commutators containing every letter, exactly as in #23. These products also lie in every deletion kernel. Continue to a degree greater than class(P), where the residual evaluates trivially. Each retained commutator has one marked occurrence of k; following its bracket path to the root and using the bound above, each other branch contributes at least the sum of the weights of its x letters. Any additional k occurrence can be counted with ordinary weight 1 (or ignored for this lower bound). Since all x_i occur, the evaluation lies in L_(r+sum_i w_i). This argument does not require P itself to have class two.

For good x use the adapted-coordinate decomposition of #23: express its image as two independent rank-one translations with lifts x_1 in P and x_2 in gamma_2(P), using one upper-row vector in [W,U]. Adjust x_1 by a kernel element to obtain x=x_1 x_2 exactly. Choose y_j lifting the f binary basis elements of U. Apply the successive deletion operation z -> z delete(z)^-1 to the word (k x_1 x_2 y_1 ... y_f)^4, deleting every letter. For any subset of retained letters other than the two cases with both x_i present and all y_j absent, its image is BAD: either a nonidentity U-component or a rank-deficient translation. Its evaluated fourth power is therefore 1. The two remaining factors evaluate to (kx)^4 and x^4 with opposite signs, because their subsets differ only by k. The relative deletion lemma gives (kx)^4 x^-4 in L_(r+f+3), regardless of order or simultaneous inversion of those two factors (the subgroup is normal). This proves the stated relative bound, not just an absolute lower central bound.

For f=2, r=0,1,2 respectively gives L_5<= [C,P], L_6<= [C,P,P], L_7=1. The bad fibers are identically zero, so multiplication by L_2 never changes the fourth power on P. This yields a smaller quotient on which to parameterize all fourth powers. In particular gamma_5(P)<=L_2, so the fourth-power function also factors through P/gamma_5(P). The value itself is not asserted to be zero.

## Reproduction and remaining obligations

Exact Python 3.13.5 run of the uploaded script (blob 64a46ec6c1ba386c976a5128755c76dac261d2be) passed:

    P filtration [82, 67, 33, 2, 0]
    J_W^2 R 2
    P filtration mod J_W² [80, 65, 31, 0]
    tensor P filtration [224, 122, 51, 0]

No GAP library search. Earlier expanded run was interrupted by execution timeout; the optimized pivot-selection version completed. No Lean/Lake/Elan/GAP available (which returned no paths). Repository cache, tests and verifier not run. The exact calculation is a finite computational proof candidate; proof of the general identities is prose. First unresolved goal: use the relative power defect restriction and J_S³ C=0 to kill the constant good fourth-power residual in C (or find a nonzero consistent extension). The exponent-eight kernel and other crowns remain open. Reproduce:

    python3 Lucchini/Research/sylow_norm_depth_check.py
    LOW_PIVOT=1 python3 Lucchini/Research/sylow_norm_depth_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The low-pivot mode is provided as an optional independent elimination order; not run in this session. Independent review #5 required. No formal declarations, graph changes, target/result/verification changes or issue closures.
