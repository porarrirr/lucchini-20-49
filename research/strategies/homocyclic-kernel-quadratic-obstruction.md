# Noncentral homocyclic 2-kernel obstruction

Refs #3, #1; mathematical research, exploration, target node only. Base 5e19a3f589bed4d0ae6269dc0996408eebb905f8. Paper proof candidate, not independently reviewed or Lean-verified. Builds on the crown witness rank note (08ce95257232a7e36b4467b33a2f8a9010a32864), centralizing kernel exclusion (aa038da0c9ee6fd9b0833ffbe32b1be6efb2f4f2), and PR #8. No assumption that the crown base centralizes the kernel.

## Claim

Let G be finite exponent-minimal, pi:G -> Q=V^t semidirect H surjective, with V a faithful irreducible F_2 H-module, D=End_H(V), r=dim_D V, s=dim_D H^1(H,V)=1, and 2<=t<=r<t+s. Put K=ker(pi) and P=pi^{-1}(V^t). Suppose K is an abelian 2-group. Then K is not homocyclic. More strongly, writing exp(K)=2^b, it must have a cyclic direct factor of order 2^(b-1). This latter conclusion is a statement about invariant factors, not about a G-invariant decomposition. Also the action of P on (K/K[2^(b-2)])[2] cannot be trivial. In particular this excludes every noncentral homocyclic kernel in the critical multiplicity-two case (by the Guralnick-Hoffman bound, t=2 implies r=2,s=1). More generally the argument works for all s=1.

Literature inputs: Detomi, Lucchini, Roney-Dougal, Coprime invariable generation and minimal-exponent groups, arXiv:1410.7569, sections 2,4,5 (https://arxiv.org/abs/1410.7569); Guralnick-Hoffman first cohomology half-dimension bound, as in aa038da0. The following algebra does not invoke classification beyond those existing crown reductions.

## 1. Witness localization

Let a=v_2(exp(G)), m=2^(a-1). All odd-prime witnesses can be independently conjugated into the preimage of any subgroup containing H (Schur-Zassenhaus applied to the elementary abelian base and a cyclic odd-order subgroup). For any proper D-linear combination f:V^t->V which is nonzero and H-equivariant, the preimage of ker(f) semidirect H is proper and realizes every odd-prime part of exp(G). Consequently every element of P whose coordinate tuple is D-linearly dependent has order dividing m; in particular all lifts of such a tuple do. More generally, using the complement conjugate with graph of a principal cocycle, a maximal-order 2-element with image (v,h) has independent coordinates modulo (h-1)V: a dependence gives a proper complement preimage realizing all odd-prime parts and containing that witness.

Since s=1, the inequalities give t=r. Thus for any maximal-order 2-element h=1 by faithfulness, and its tuple has full rank. Also exp(K)<2^a, since pi^{-1}(H) realizes all odd-prime parts. The diagonal one-copy subgroup V semidirect H has the same exponent as Q (Q embeds in (V semidirect H)^t); its preimage is proper, so v_2(exp(Q))<a. Since H^1 is nonzero, |H| is even by coprime averaging. An involution of H acts nontrivially on V, producing an element of order 4 in V semidirect H. Therefore a>=3. A maximal-order 2-element x lies in P and x^2 in K has order m; hence exp(K)=m=2^b, b=a-1>=2. P is a 2-group since K and V^t are.

## 2. Reduce the high layers of K

Use additive notation for K. Write K[j]={k:jk=0}, N=K[2^(b-2)], K0=K/N, P0=P/N, W=P0/K0=V^t, T=K0/K0[2]. Then K0 has exponent 4, T is an F_2-space, and doubling defines an injection j:T -> K0[2] with image 2K0. An element k in K has order dividing 2^(b-1) iff its image in K0 is killed by 2. The square of a lift of a rank-deficient tuple thus lies in K0[2]. The square of the maximal witness x has order 4 in K0. In particular its square has nonzero image in T.

Let alpha_w be the conjugation action on K0 of any lift of w in W (well-defined since K0 is abelian). For rank-deficient w and arbitrary k in K0, the squares of lifts y and yk both have zero image in T. The square identity gives (1+alpha_w)k=0 in T; hence alpha_w acts trivially on T. The rank-deficient coordinate subspaces span W since t>=2, so all alpha_w act trivially on T. Thus [P0,K0] lies in K0[2].

Assume for contradiction that P0 centralizes K0[2]. This is automatic if K has no cyclic factor of order 2^(b-1): in that case K0 is homocyclic of exponent 4, K0[2]=2K0, and the trivial action on T implies trivial action on 2K0 by the doubling isomorphism. In the more general mixed case we may assume centralization directly.

For each w define A_w:T->K0[2] by A_w(k+K0[2])=(alpha_w-1)k. It is well-defined and additive, and the maps w->A_w are F_2-linear: alpha_u alpha_v-1=(alpha_u-1)+(alpha_v-1)+(alpha_u-1)(alpha_v-1), and the last term vanishes because the first difference kills K0[2] and the second has image there. The choice of convention for conjugation is immaterial (alpha_w is an involution because w has order at most 2 and K0 is abelian).

## 3. Quadratic and commutator identities

In P0/K0[2], the subgroup T is central and the quotient W is elementary abelian. Consequently f:W->T, f(w)=y^2 mod K0[2] for a lift y, is well-defined (changing by k changes the square by (1+alpha_w)k, zero in T). Its polar form B(u,v)=[y,z] mod K0[2] is F_2-bilinear and alternating, and f(u+v)=f(u)+f(v)+B(u,v). These are the class-two commutator and square identities. The function f vanishes on rank-deficient tuples, and f is nonzero on the tuple of x.

A second constraint uses the next layer, not just the class-two quotient. If f(u)=0 and y lifts u, then y^2 belongs to K0[2] and commutes with any lift z of v. Choose commutator convention [y,z]=y^{-1}z^{-1}yz and conjugation k^y=y^{-1}ky. Writing c=[y,z] in K0, the identity [y^2,z]=[y,z]^y [y,z] gives 0=(1+alpha_u)c. Thus, since K0 has exponent 4,

    A_u(B(u,v)) = j(B(u,v))   whenever f(u)=0.

This equation is the key extra obstruction. No assumption [P,K]=1 has been made.

## 4. Exclude t>=3, and then t=2

For t>=3, f is zero on each coordinate subspace and on sums of any two coordinate subspaces. Hence B vanishes on each pair of coordinate subspaces, and by bilinearity B=0. Expanding f on the sum of all coordinates gives f=0, a contradiction.

For t=2 we have r=t=2. Identify V=D^2. Define C(a,b)=B((a,0),(0,b)). The function f(a,b)=C(a,b), since its restrictions to the coordinate subspaces vanish. For any lambda in D, the tuple (a,lambda a) is dependent, so C(a,lambda a)=0. Expanding C(a+b,a+b) gives symmetry in characteristic 2. Expanding C(a+b,lambda(a+b)) then gives the balancing relation C(a,lambda b)=C(lambda a,b). In a D-basis e1,e2, the same-coordinate terms vanish and the balancing relation gives

    C(a,b)=L(a1*b2+a2*b1),

where L:D->T is the F_2-linear map z->C(e1,z e2). It is nonzero because f is nonzero. For every nonzero a, the determinant with first entry a maps V onto D, so C(a,V)=im(L)=U, a single nonzero F_2-subspace of T independent of a.

For every nonzero a, f(a,0)=0. Section 3 forces A_(a,0)|_U=j|_U. Take distinct nonzero a,a' in V (possible since dim_D V=2); a+a' is nonzero. Linearity of A gives A_(a+a',0)|_U=j+j=0, whereas the same constraint gives j|_U. The injection j and U!=0 give a contradiction.

Thus centralization of K0[2] is impossible, and in particular the homocyclic case and the case with no adjacent lower invariant factor are excluded. This argument permits high nilpotency class of P and nontrivial action on K.

## 5. Checks and remaining obligation

The condition C(a,lambda a)=0 is essential. Just vanishing on individual coordinates would permit dihedral examples: a dihedral 2-group with rotation of order 2^(b+1) and K generated by its square is an extension of C2^2 by a cyclic group of order 2^b; two reflections of order 2 can multiply to a maximal-order rotation. This does not satisfy the rank-deficient conditions above. The exhaustive scalar bilinear-form check in Lucchini/Research/crown_homocyclic_check.py verifies the determinant step for D=F2 and F4 (16 and 65536 possible forms, respectively; exactly 2 and 4 admissible). Python 3.13.5, command python3 Lucchini/Research/crown_homocyclic_check.py. This is not group-library coverage or a Lean proof.

First unresolved case with s=1 and abelian 2-kernel: K has cyclic factors of adjacent highest orders 2^b and 2^(b-1), and P acts nontrivially on K0[2]. Then the commutator identity above has a nonzero correction from conjugation of y^2 and the map A need not descend to T. Need to control that action using minimal-exponent or G-module conditions, or construct a counterexample. Nonabelian kernels, odd characteristic and s>1 also remain. No assertion of target resolution or change to graph, Target, Result, or selected route.

Local lean/lake/gap unavailable; git ls-remote fails DNS for github.com. Cannot run verifier in this environment; no PR before the AGENTS.md verification requirement. Next command on configured checkout: python3 Lucchini/Research/crown_homocyclic_check.py && lake exe cache get && python3 scripts/verify.py. Independent mathematical review then formalization.
