# Frattini square-map obstruction without a nilpotency-class assumption

Mathematical research, exploration; refs #1, #3, #18, #80, #82, #83. Graph node `target` (off-route candidate). This strengthens the generator-rank-four part of #83 and gives an elementary-Frattini criterion for arbitrary characteristic-two fields. No selected route or formal status is claimed.

## Setting

Let D be a finite field of characteristic two, W=M_2(D) additively, H=SL_2(D), and Q=W semidirect H with left matrix action. Let pi:G→Q be onto with finite 2-group kernel K. Put N=pi^-1(W), F=Phi(K), U=K/F. Call full-rank translations good, all other 2-elements bad (including identity). Assume there is a power m=2^b, b>=2, such that all bad lifts have m-th power one and a lift x of a good translation has order 2m. Then exp K=m: the identity is bad and x^2 lies in K with order m. All lifts over 2-elements are 2-elements.

We use the standard Frattini and Burnside basis facts: Phi(P)=P^2[P,P] for a finite 2-group P, and a tuple lifting a basis of P/Phi(P) generates P. See e.g. *Finite p-groups*, chapter 1 of E. I. Khukhro, *p-Automorphisms of Finite p-Groups*, Cambridge University Press (https://www.cambridge.org/core/books/abs/pautomorphisms-of-finite-pgroups/finite-pgroups/6487480B45D66AE11D3131D21CCB1849). In particular the kernel of Aut(P)→GL(P/Phi(P)) is a 2-group: it acts freely on the set of ordered lifts of a fixed basis, whose size is |Phi(P)|^d, so its order divides that power of two.

## 1. Elementary Frattini subgroup, arbitrary class

Claim: if F is elementary abelian, W acts trivially on U, and U^H=0, no such extension exists. Neither centrality of F nor class two of K is assumed. In particular this excludes any K with elementary F and nontrivial irreducible Q-module U.

Proof. Since squares in K belong to F, exp K<=4, hence m=4. Conjugation on U factors through Q because K acts trivially on its Frattini quotient. W acts trivially by assumption, so N/F is a central extension of the elementary abelian group W by the elementary abelian U. Its square function s:W→U, s(w)=y^2 F for a lift y of w, is well-defined and quadratic over F2; its polar is the bilinear commutator form in N/F. No statement about centrality of F in N is needed. Conjugating lifts proves H-equivariance of s.

For every rank-one w=u v^T choose a nonzero D-linear functional ell on D^2 with kernel Du. The transvection h=1+u ell has order two, determinant one, and image(1+h)=Du. Choose c with ell(c)=1 and a=c v^T. Then (a,h)^2=(w,1), so (a,h) is a bad order-four element. If t lifts (a,h), t^4=1 and t^2 lifts w. Therefore s(w)=1 (zero in additive U). Also s(0)=0.

Write w by columns (u,v). Rank-one vanishing gives s(u,0)=s(0,v)=0. Quadratic polarization gives s(u,v)=B(u,v) for an F2-bilinear B:D^2 x D^2→U. The relations B(u,lambda u)=0 hold for all lambda in D. Polarizing in u gives B(u,lambda v)=B(v,lambda u). Taking lambda=1 gives symmetry, and then D-balance B(u,lambda v)=B(lambda u,v). In a D-basis e1,e2 the diagonal terms vanish, so B(u,v)=L(det(u,v)), with L(d)=B(e1,d e2) additive. In particular s(w)=L(det w). Equivariance and determinant invariance give im L <= U^H. Thus s=0, and every translation lift y satisfies y^2 in F, hence y^4=1. This contradicts the good witness.

If U is nontrivial irreducible, the fixed subspace U^W is nonzero (a 2-group acting on a nonzero characteristic-two module has fixed vectors, e.g. orbit counting), and Q-invariant because W is normal. Thus W fixes U. If U^H were nonzero it would then be the Q-fixed space, impossible for a nontrivial irreducible. This proves the particular case. It does not require the central-derived hypothesis of #82. For clarity, irreducible means no nonzero proper invariant subspace, and nontrivial means the group action is not the trivial one.

More generally, still with F elementary and W acting trivially on U, any good fourth-power witness must have its square in the inverse image of im L<=U^H, where dim_F2 im L <= [D:F2]. Thus every element in that inverse image having order at most two would also suffice for exclusion.

## 2. A nontrivial irreducible Frattini quotient forces a large non-elementary F

Now D=F4, so H=A5. Q is perfect: H is perfect and [W,H]=W since upper and lower transvections give both row subspaces. Every nontrivial quotient of Q has order divisible by 5: a quotient killing H kills W as well; otherwise it contains the image A5 of H.

Assume U is a nontrivial irreducible Q-module. Let A be the conjugation image of G in Aut(F) and J the image of K, a normal 2-subgroup of A. If 5 does not divide |A|, then A/J, a quotient of Q, is trivial. Since J is a quotient of K, J/Phi(J) is a quotient of U by a G-equivariant linear map. But G acts trivially on J/Phi(J) because A=J acts by inner conjugations. Irreducibility and nontriviality of U force J/Phi(J)=0, hence J=1. Thus G centralizes F.

In this event F is abelian, K has class <=2 and all commutators have order <=2 (since squares are central). In multiplicative notation define T=F/(F^2 Omega_1(F)). The square map kF→k^2 mod F^2 Omega_1(F) is well-defined and a homomorphism because the correction commutators have order <=2. It is onto because F is generated by squares and commutators, and is G-equivariant. The target is elementary abelian with trivial G-action, so T=1. The equality F=F^2 Omega_1(F) forces exp F<=2, by the structure of finite abelian 2-groups (if exp F>=4 then the right side has smaller exponent). Section 1 now contradicts the selective witness.

Consequently 5 divides |A|. By the Burnside kernel fact, 5 divides the action image on F/Phi(F). In particular d(F)>=4 since |GL_i(2)| has no factor 5 for i<=3. Section 1 also excludes elementary F, so |F|>=32.

In fact |F|=32 is impossible. Then d(F)=4 and L0=Phi(F) has order 2. The G-action on F/L0 has order divisible by 5 and is irreducible: any proper invariant subspace would give a block upper triangular image whose order divides a power of 2 times |GL_i(2)||GL_(4-i)(2)|, which has no factor 5. The normal 2-subgroup K therefore acts trivially on F/L0 by the same fixed-space argument. G fixes L0 pointwise because it has order 2.

If F is abelian, its square map F/L0→L0 is a nonzero linear G-equivariant map to a trivial module (L0=F^2), contrary to irreducibility. If F is nonabelian, [F,F]=L0 and Z(F)/L0 is a proper G-invariant subspace. Thus Z(F)=L0, so F is extraspecial. The commutator form on F/L0 is a nondegenerate alternating pairing to L0. Every automorphism of F acting trivially on F/L0 fixes L0, and has the form u→u chi(uL0) for a linear character chi:F/L0→L0. Nondegeneracy realizes every such character by conjugation by an element of F. As K acts trivially on F/L0, this gives K=F C_K(F). Put C=C_K(F). The two factors commute and F∩C=Z(F)=L0. The square/commutator formula for Frattini subgroups gives

    Phi(K) = Phi(F) Phi(C).

Here Phi(C) <= Phi(K)∩C = F∩C=L0, because all squares and commutators in C belong to Phi(K). Hence Phi(K)<=L0, contradicting Phi(K)=F of order 32.

Thus any such kernel with a nontrivial irreducible U must satisfy |Phi(K)|>=64 and d(Phi(K))>=4. This conclusion has no assumed nilpotency class or exponent.

## 3. Consequence for four-generator kernels

Still D=F4. If the Q-action on U is trivial, the conjugation image of G on K is a 2-group by the Burnside kernel fact. Modulo Inn(K) its image is a 2-group quotient of the perfect Q, hence trivial. Thus C_G(K) surjects onto Q. Any lift x of a good translation can be written x=kc, k in K, c in C_G(K), with k,c commuting; so c^m=x^m. But C_G(K)∩N is a central extension of W by Z(K). It has class at most two, and its commutators have exponent at most two since squares belong to its central kernel. As m is divisible by 4, its m-th power map is multiplicative. It kills Z(K) and all lifts of rank-one translations, which generate modulo Z(K). This forces c^m=1. Thus the trivial action is impossible (independent overlap with #80/#83). In particular d(K)>=4 because GL_i(2) for i<=3 has no factor 5.

If d(K)=4, the nontrivial action of Q on U has image order divisible by 5, and the block argument above forces U irreducible. Section 2 applies, giving

    |K|=|U||Phi(K)| >= 16*64 = 1024.

This extends the rank-four part of #83: all four-generator selective 2-kernels of order <=512 are excluded. It does not exclude all kernels of order <=512: d(K)>=5 remains possible there. No reliance on the reported abelian-kernel relation-module calculation. The whole selective route for D=F4 and the original conjecture remain open.

## 4. Checks, limits and handoff

The companion Python 3.13.5 script checks the GL orders, explicitly constructs UT4(F2) with its noncentral elementary abelian Frattini subgroup of order eight (so elementary Frattini is not synonymous with class two), and checks the nondegenerate commutator duality in an explicit extraspecial group of order 32 (all 16 central shears are inner; 16384 products). These are exact small sanity checks of the ingredients, not an enumeration of crown extensions or a proof by computation. Executed Git blob 1deaa3e04ac25eda2813ffbe20b74aee2326c7b1. No GAP search.

Lean/Lake/Elan/GAP unavailable locally; git ls-remote failed DNS. Repository cache/tests/verifier NOT RUN. Independent mathematical review #5 and Lean formalization required. No changes to Target, Result, graph, STATUS, verification files or selected route. No issue closure.

First formal obligation: central elementary extension square function is well-defined and its bilinear polarization, then the rank-one determinant factorization in section 1. First remaining mathematical obligation: reducible U (particularly d(K)=5), or d(K)=4 with non-elementary Phi(K) of order >=64. The full class-two test #74 also remains unresolved. Next commands from a configured checkout:

    python3 Lucchini/Research/frattini_square_map_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
