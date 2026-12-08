# A class-three Frattini tensor obstruction for SL2 crowns

Refs #1, #3, #18, #111; graph node target; exploration; primary role mathematical research. Paper proof candidate, not Lean-verified. This is conditional exclusion of a subclass, not a complete solution. The class-three collection argument below is included so that the new obstruction can be checked independently of the unmerged #111.

## 1. Hypotheses and claimed delta

Let D=F_(2^f), H=SL2(D), W=M2(D) additive under the left H action, Q=W semidirect H. Let pi:G->Q be a finite surjection with kernel K. Call a 2-element of Q BAD if it is not a full-rank translation. Assume all 2-elements over BAD have order dividing m=2^b, and some 2-element x over a full-rank translation has order 2m. Put N=pi^-1(W), choose P in Syl_2(N) containing x and S=P intersect K. Thus P/S=W. Assume class(P)<=3. The following conclusions do not use any abelian-kernel lattice certificate.

* Write E=P/Phi(P) and rho:E->W. The trilinear top-commutator tensor T on E (defined below) cannot vanish on all triples with an entry in ker rho. In particular S cannot be contained in Phi(P).
* More strongly there is no F2-linear section s:W->E of rho such that every nonzero rank-one w has a lift u in P of order dividing m/2 whose Frattini image is s(w). Consequently d(P)>=4f+1.
* When K is a 2-group (so P=N is normal), E is an H-module. If rho splits as an H-module map and G/Phi(P) has an involution mapping to a nonidentity transvection in H=G/P, the selective extension is impossible. In particular it is impossible if both the module sequence and the extension over H split. The same argument works after normalizing P, provided these splitting hypotheses hold in the normalized group.
* Without a class bound, if S<=Phi(P), every such maximal witness satisfies x^m in gamma_4(P), by applying the obstruction to P/gamma_4(P) and its ambient quotient after normalizing P. This is a restriction on the base preimage, not on the full Sylow 2-subgroup of G.

It is not legitimate to replace S<=Phi(P) by K<=Phi(G). The latter does not generally imply the former. The two splitting hypotheses are not known for general selective extensions.

## 2. Short rank-one lifts and class-three collection

Every rank-one w in W has image line L in D^2. Take a nonidentity transvection h with im(1+h)=L. Choose v with (1+h)v=w (columnwise). Then (v,h) has order four in Q and square w. Choose a Sylow 2-subgroup of pi^-1(W semidirect <h>) containing P, and lift (v,h) there to t. This subgroup intersects N in P and surjects onto W semidirect <h>. Since t is BAD, t^m=1 and u=t^2 lies in P, projects to w and satisfies u^(m/2)=1. The case m=2 is impossible. From now on m>=4. Let U contain one short lift for every nonzero rank-one w. Then P=<S,U>.

Use [a,b]=a^-1 b^-1 a b and [a,b,c]=[[a,b],c]. Put C=gamma_2(P), L=gamma_3(P). Then C is abelian, L is central, C<=S, and exp C divides m because every element of S has order dividing m. Moreover exp L divides m/2: for c in C, k in S, the subgroup <c,k> is class at most two and exponent dividing m, so class-two collection of (ck)^m gives [c,k]^(m/2)=1. For u in U, [c,u] is central and [c,u]^(m/2)=[c,u^(m/2)]=1. These commutators generate L, using P=<S,U> and centrality of L.

For class-three groups standard collection, or induction moving x past y and the two central triple commutators, gives
    (xy)^n=x^n y^n [y,x]^binom(n,2) [y,x,x]^binom(n,3)
                 [y,x,y]^(binom(n,2)+2binom(n,3)).
At n=m the triple coefficients are divisible by m/2, so
    (xy)^m=x^m y^m [y,x]^(m/2).
Also [x^m,y]=[x,y]^m[x,y,x]^binom(m,2)=1. Thus B(x,y)=[x,y]^(m/2) is central, elementary abelian valued, alternating and bilinear (the triple terms in the commutator product formulas vanish after the m/2-th power). For k,l in S and u in U, the products kl and ku are BAD, so this power identity gives B(k,l)=B(k,u)=1. Hence B kills S in either entry. The m-th power map F(w)=x^m for a lift x of w is well-defined, with polarization B on W, and vanishes for all rank-one w. Its values have order dividing two: all generators S union U have trivial m-th powers and their products have m-th powers given by products of B values. We write elementary abelian groups additively henceforth.

Writing a matrix as two columns (v,w), F(v,w)=beta(v,w) for a binary bilinear beta since the single-column values vanish. Rank deficiency gives beta(v,lambda v)=0 for every lambda in D; polarization gives symmetry and D-balancing. Expanding in a D-basis of D^2 yields F(w)=lambda_0(det w) with lambda_0:D->Omega_1(Z(P)) F2-linear. Thus B(a,b)=lambda_0(delta(a,b)), where delta(a,b)=det(a+b)+det(a)+det(b). The witness requires lambda_0 nonzero.

Put A=L^(m/4), an elementary abelian group, and define
    T(a,b,c)=[a,b,c]^(m/4).
Triple commutators are trilinear modulo gamma_2(P) in a class-three group; since the target A has exponent two, this factors through E=P/(P^2 gamma_2(P))=P/Phi(P). It is alternating in the first two entries and satisfies the Jacobi identity T(a,b,c)+T(b,c,a)+T(c,a,b)=0 (Hall-Witt in class three). For every short u, the formula
    1=[v,u^(m/2)]=[v,u]^(m/2)[v,u,u]^binom(m/2,2)
gives, because binom(m/2,2) is m/4 times an odd integer,
    T(v,u,u)=B(rho(v),rho(u)).                                      (1)
This equality is interpreted in Omega_1(Z(P)). All B values lie in A, because B kills S and is bilinear and the short u generate W. All F values likewise lie in A.

## 3. Tensor lemma over W

Let T0:W^3->A be any F2-trilinear map alternating in the first two entries and satisfying Jacobi. Let lambda:D->A be F2-linear. Suppose
    T0(v,u,u)=lambda(delta(v,u))
for all v and all nonzero rank-one u. Then lambda=0 (in fact T0=0).

Proof. For rank-one a,b with a+b rank one, polarize the displayed equality in u:
    T0(v,a,b)+T0(v,b,a)=0.
Jacobi and symmetry in the first two entries give T0(a,b,v)=0. The same is automatic when a=b or either is zero. Thus for fixed v the alternating bilinear map S_v(a,b)=T0(a,b,v) vanishes on every pair of matrices with a common one-dimensional image or a common one-dimensional row direction.

Write a=(x,y), b=(x',y') by columns. Since each single-column subspace consists of rank-deficient matrices, S_v vanishes on pairs in the same single-column subspace. Therefore
    S_v(a,b)=beta_v(x,y')+beta_v(x',y),
where beta_v(x,y)=S_v((x,0),(0,y)). The common-image condition gives beta_v(x,d x)=0 for all d in D. Polarizing at x+x' shows beta_v(x,d x')=beta_v(x',d x), so beta_v is symmetric (d=1) and D-balanced. In a D-basis e1,e2, its same-axis terms vanish and its mixed terms give
    beta_v(x,y)=mu_v(det(x,y)),
    S_v(a,b)=mu_v(delta(a,b)),
where mu_v:D->A is F2-linear, uniquely determined by evaluation on x=e1, y=d e2. In particular v->mu_v is F2-linear.

For every nonzero rank-one u, delta(-,u):W->D is surjective (one nonzero matrix entry pairs with the opposite matrix unit, with arbitrary scalar). Evaluating the hypothesis yields mu_u=lambda. Choose distinct nonzero a,b in a two-dimensional F2-subspace of a single-column subspace; then a,b,a+b are rank one and nonzero. Linearity gives
    lambda=mu_(a+b)=mu_a+mu_b=lambda+lambda=0.
Since rank-one matrices span W, all mu_v vanish, and T0=0. QED.

If the group tensor T descends to W, equation (1) supplies exactly this lemma, contradicting the witness. Descent holds if S<=Phi(P), or more generally when T kills ker rho in each entry. Even without descent, if a section s satisfying the short-lift property exists, apply the lemma to T0(a,b,c)=T(s(a),s(b),s(c)); equation (1) holds by definition of the section. Thus such a section cannot exist. In particular rho cannot be an isomorphism. Since dim W=4f, d(P)=dim E>=4f+1.

## 4. H-module consequence and deeper lower central term

When K is a 2-group, P=N is normal. Conjugation on E factors through H=G/P. For each nonidentity transvection h choose a lift t of the pure (0,h), and write a_h=t^2 Phi(P) in ker rho. For p in P, (pt)^2 has Frattini image
    a_h+(1+h)(p Phi(P)).
All these are short lifts, since pt projects to a BAD 2-element and belongs to the 2-group above <h>. In particular the whole affine subspace a_h+(1+h)E consists of images of short lifts. Applying (1) to three entries in this affine subspace and polarizing shows T(z,z',v)=0 for all z,z' in (1+h)E, v in E, irrespective of a_h. More explicitly the map q_v(z)=T(v,z,z) has polarization T(z,z',v) by Jacobi; its restriction to the affine subspace agrees with the linear B(rho(v),rho(z)), so its second difference is zero.

Suppose E->W has an H-equivariant section s, and G/Phi(P) contains an involution above some nonidentity transvection h in H. Its image in Q is (w,h) with (1+h)w=0. Since ker(1+h)=im(1+h) on W, conjugation by a translation turns it into a pure h. Lift to t in G; then a_h=0. All nonidentity transvections of H are conjugate (diagonal scalings act by squares on the nonzero parameter and every element of D^* is a square), so the same holds for every h. Now each rank-one w lies in (1+h)W for some h, and s(w) lies in (1+h)E. It has a short lift. This contradicts Section 3. No split lift in G itself is required.

For arbitrary class, first replace G by N_G(P). The Frattini argument G=N N_G(P), together with pi(P)=W, shows this normalizer surjects onto Q and retains x. Its base preimage has normal Sylow P. The characteristic subgroup gamma_4(P) is therefore normal in the normalizer and contained in K. In the quotient, the image of P is a Sylow 2-subgroup of class <=3; all BAD bounds are inherited because any 2-element downstairs lifts to a 2-element upstairs. If S<=Phi(P), its image lies in Phi(P/gamma_4(P)) (Frattini of a finite 2-group commutes with quotient). If x^m survived, the class-three obstruction would contradict it. Thus x^m belongs to gamma_4(P). The analogous statement without the Frattini assumption is not proved.

## 5. Exact linear tests and a failure control

Run node Lucchini/Research/class_three_frattini_tensor_check.js. The exact GF(2) test uses variables for T0(i,j,k) with i<j and a scalar lambda coefficient for each field basis vector. It adds the Jacobi relations for each distinct basis triple and equation (1) for every rank-one matrix and every basis v. Bitset Gaussian elimination with the tensor variables first forces each lambda coefficient to zero. In fact the full column rank in these tests also kills every tensor coordinate.

Executed the regression algorithm in V8, with these outputs:
    f=1: variables 24+1, Jacobi 4, rank-one 9, short rows 36, rank 25, controls 170
    f=2: variables 224+2, Jacobi 56, rank-one 75, short rows 600, rank 226, controls 1404
    f=3: variables 792+3, Jacobi 220, rank-one 567, short rows 6804, rank 795, controls 9568
All forced-zero tests and controls passed. The submitted JS contains the same regression algorithm; the uploaded source was not independently executed through Node.

The descent assumption cannot simply be dropped from the tensor lemma. Let E=W direct sum F2, ell the extra coordinate, B any nonzero scalar determinant polarization pulled back to E. Define
    T(a,b,c)=ell(a)B(b,c)+ell(b)B(a,c).
This is trilinear, alternating in the first two arguments, and Jacobi holds by cancellation. For the selected lift u=(w,1), T(v,u,u)=B(v,w), for every w and v. Thus the short-lift equations with unrestricted representatives do not imply B=0. This is a rigorous counterexample to the auxiliary tensor-only implication, not a group extension and not a counterexample to 20.49. The code verifies this model on the basis triples and all rank-one representatives.

## 6. Remaining obligation and reproducibility

The new obstruction works for every field degree and exponent parameter, and no abelian-kernel computation is used. It does not eliminate class-three preimages with a nontrivial Frattini kernel, a nonsplit module sequence, or a transvection whose lifts modulo Phi(P) all have order four. The tensor control demonstrates why abstract Jacobi and short-root conditions alone are insufficient. The next goal is to combine the affine subspaces a_h+(1+h)E for all h with group-level compatibility of the a_h and the square/commutator structure, particularly the one-dimensional Frattini kernel case. In the fixed F4 branch, d(P)>=9 under class<=3. Higher-class and other crown types remain open.

Lean/Lake/Elan/GAP not found (command -v); git ls-remote failed: Could not resolve host: github.com. Lean v4.36.0, cache, repository unit tests and scripts/verify.py NOT RUN. No formal theorem or linked dependency is claimed. No graph, Target, Result, STATUS, active_route or verifier changes. Independent review #5 required. First formal goal: establish the class-three triple-commutator power tensor and its descent to P/Phi(P), then formalize the elementary determinant tensor lemma. Reproduction in a configured checkout:
    node Lucchini/Research/class_three_frattini_tensor_check.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not close #1 or #3.
