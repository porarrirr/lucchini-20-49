# Outer-action multiplicity and p-critical monolithic reduction for crown extensions

Issue #3, parent #1. Mathematical research, exploration. Base main 5e19a3f589bed4d0ae6269dc0996408eebb905f8. Paper proofs, not Lean-verified or independently reviewed. Related: PR #8, aa038da0c9ee6fd9b0833ffbe32b1be6efb2f4f2 (centralized abelian kernels), e911cbcb3f4c7919ea1a33dea69bf9ff0ff29779 (power support), and the parallel dot-crown-outer-action and dot-monolithic-p-core investigations. The multiplicity bound, periodic cross-term refinement, p-kernel GL bound, and small-kernel exclusion below are the main mathematical delta; outer-action and monolithic reductions may overlap parallel work. No graph link or active route is asserted.

## 1. Local hypotheses and statement

Let pi:G -> Q=W semidirect H be an epimorphism of finite groups with kernel K, W=V^t, where V is a faithful irreducible F_p H-module, t>=2. Put D=End_H(V), r=dim_D V and s=dim_D H^1(H,V). In the critical crown case assume t<=r<t+s. Write p^a for the p-part of exp(G), p^b for that of exp(Q), and m=p^(a-1). We use only the following two local hypotheses:

(L1) a>b.
(L2) For every proper subgroup B of Q containing a conjugate of H, all p-elements in pi^(-1)(B) have order dividing m.

For an exponent-minimal G these follow as follows. Every q-element of Q, q!=p, is conjugate into H, by Schur-Zassenhaus in the preimage of its cyclic image in H. Thus pi^(-1)(B) realizes each non-p prime-power part of exp(G) (conjugate a maximal q-power element in G). This proves L2. The first-coordinate subgroup V semidirect H is proper and has exponent exp(Q) because Q embeds in (V semidirect H)^t; its preimage must therefore lose the p-part, giving L1. In particular exp(K)_p<=m.

Let rho:Q -> Out(K) be the outer action induced by conjugation. Its restriction to W has kernel W_0, a semisimple H-submodule isomorphic to V^k. The conclusions are:

* k<=2; if t=2 in the critical crown case, k<=1.
* For a p-element x of order p^a with H-component h, let L=ord(h), n=m/L. If k>=2 then neither (p divides n and p divides binomial(n,2)) nor (p divides n and N_h=0 on V) can hold, where N_h=1+h+...+h^(L-1). In particular, if h=1, then k<=1 for odd p or m divisible by 4. For odd p and k>=2 one needs L=m; for p=2 and k>=2 one needs L=m or L=m/2 with N_h nonzero.
* In the critical crown case rho(Q) is isomorphic to V^(t-k) semidirect H with t-k>=max(1,t-2). In particular H embeds in Out(K).
* If p does not divide |Z(K)|, k=0, without the critical dimension assumptions.
* If K is a p-group in the critical case, H embeds in GL_{d(K)}(p).
* After factoring a normal subgroup inside K while preserving p^a, one may assume G is monolithic and all its nontrivial normal quotients lose the p^a part. For a p-group kernel in that reduction, the unique minimal normal subgroup is in Phi(G). These conclusions also apply to a kernel with a normal p-complement after this quotient reduction.

## 2. Centralizer lifts of the inner-action coordinates

Choose an H-invariant complement W_1 to W_0 and decompose W_0 into k copies of V. Such decompositions exist because W is a direct sum of simple modules. Define C=C_G(K) intersect pi^(-1)(W_0). Then C is normal in G, pi(C)=W_0, and ker(pi|C)=Z(K). Indeed a lift of w in W_0 acts on K by an inner automorphism; multiplying it by an appropriate element of K gives a lift centralizing K. Since C/Z(K) is elementary abelian and Z(K) is central in C, C has class at most two and its commutators have exponent dividing p (use [u^p,v]=[u,v]^p and u^p in Z(K)). This works for arbitrary K, including nonabelian and mixed-characteristic K.

Choose a maximal p-power element x of G, with pi(x)=(w_0+w_1,h). Let S be a Sylow p-subgroup of pi^(-1)(W semidirect <h>) containing x. Since C is normal therein, S intersect C is Sylow in C and maps onto W_0. Choose u_i in S intersect C lifting the i-th W_0 coordinate of w_0. Put y=(u_1...u_k)^(-1)x; then pi(y)=(w_1,h). For any subset A of {1,...,k}, put x_A=(product of u_i for i in A, in order)y. Each belongs to the p-group S. If A is proper, pi(x_A) lies in a proper subgroup containing H (omit a coordinate), so x_A^m=1 by L2.

Let u_{ij}=y^j u_i y^(-j) for j=0,...,m-1; these lie in C. Expanding x_A^m, then reordering the rectangular product by coordinate and time using central commutators gives
    x_A^m = (product of U_i for i in A)(product of C_ik for i<k in A)y^m,
where U_i=product_j u_{ij}, and C_ik is the product of commutators [u_{k,j},u_{i,l}] for j<l (using [a,b]=a^(-1)b^(-1)ab). For clarity, the second subscript k in C_ik is a coordinate label rather than the number of inner coordinates. No commutator is moved across y^m. Thus C_ik is independent of A. If there are at least three inner coordinates, the empty, singleton, and pair equations give y^m=1, U_i=1 and C_ik=1. The full subset would give x^m=1, impossible. Therefore the number of inner coordinates is at most two.

## 3. Periodic refinement when there are two inner coordinates

The commutator map of C induces an alternating F_p-bilinear map
    B: W_0 x W_0 -> Omega_1(Z(K)),
written additively. It is well-defined because changing lifts by Z(K) has no effect. Conjugation by y on W_0 is h. If v_i denotes pi(u_i), the correction term for i<j equals the sum of B(h^e v_j,h^f v_i) over 0<=e<f<m.

As L divides m by L1, partition the index interval into n=m/L consecutive blocks of length L. The summands are periodic in both indices with period L. Splitting into within-block and cross-block terms gives the exact identity
    C_ij = n sum_{0<=e<f<L} B(h^e v_j,h^f v_i)
           + binomial(n,2) B(N_h v_j,N_h v_i).
Here the equality is in the additive p-torsion of Z(K). It vanishes if p divides both n and binomial(n,2), or if p divides n and N_h=0 on V. For k>=2, the empty and singleton equations already give y^m=1 and U_i=1. When all cross terms vanish the full-subset equation contradicts x^m!=1. Since n is a p-power, for odd p this excludes n>=p, and for p=2 it excludes n>=4 and also n=2 with N_h=0. In the h=1 case the stated bound follows directly. The arithmetic exception p=2,n=2 can genuinely yield a nonzero cross term (the checker tests this); it is not eliminated by this counting argument.

## 4. Critical multiplicity two and outer action

Use the Guralnick-Hoffman bound 2s<=r for a faithful irreducible module, applied over the field D. References: Detomi-Luccchini-Roney-Dougal, Coprime invariable generation and minimal-exponent groups, arXiv:1410.7569, sections 2 and 5; Guralnick-Hoffman, The first cohomology group and generation of simple groups, Groups and Geometries (1998), Theorem 1. If t=2 and t<=r<t+s, integer arithmetic yields r=2,s=1.

For any maximal p-power x with pi(x)=(v_1,v_2;h), if h!=1 then V/(h-1)V has D-dimension at most one, so some nonzero (c_1,c_2) in D^2 satisfies c_1 v_1+c_2 v_2=(h-1)z. The surjective map Q -> V semidirect H induced by (c_1,c_2) sends pi(x) to a conjugate complement element, and the preimage of that complement is a proper subgroup containing a conjugate of H. This contradicts L2. Thus h=1. If p=2, s>0 implies 2 divides |H| by the averaging argument for coprime cohomology; an involution of H acts nontrivially on V by faithfulness and hence some (v,h) has order 4 in Q. So m is divisible by 4 by L1. For odd p, m is divisible by p. Section 3 gives k<=1 in either case.

It follows for all critical crowns that rho(W) is nonzero, isomorphic as H-module to V^(t-k) with t-k>=max(1,t-2). This is a faithful H-module; if rho(h)=1 then h acts trivially on it, so h=1. Also if rho(h) lies in the abelian group rho(W), the same argument gives h=1. Hence rho(Q) is precisely a subgroup of Out(K) isomorphic to V^(t-k) semidirect H.

If p does not divide |Z(K)| and k>0, the map S intersect C -> W_0 is an isomorphism, by its surjectivity and p'-kernel. Choose u in S intersect C lifting w_0, and y=u^(-1)x. By L2, y^m=1. The product of the m conjugates y^j u y^(-j) belongs to S intersect C (normal in S). Its image is the norm sum of h^j w_0, zero since (w_0,h)^m=1 in Q by L1. Injectivity gives x^m=1, contradiction. Hence k=0.

If K is a p-group, the kernel of Aut(K) -> GL(K/Phi(K)) is a p-group (Burnside basis theorem for automorphisms) and contains Inn(K). Thus Out(K) -> GL_{d(K)}(p) has p-group kernel. Its intersection with the embedded H is a normal p-subgroup of H, which must be trivial: a normal p-subgroup has nonzero fixed space on the faithful irreducible module V, the fixed space is H-invariant, and faithfulness then forces that subgroup to be trivial. This proves H embeds in GL_{d(K)}(p).

## 5. Preserve the local p-obstruction in a monolithic quotient

This reduction does NOT assume exponent-minimality descends to quotients.

For any normal N of G contained in K with p^a dividing exp(G/N), the quotient extension onto Q satisfies L1 and L2 with the same a,b. Indeed a p-element of maximal order p^a in G/N lifts to a p-element of order p^a in G: take the p-component of any lift (choose a power congruent to 1 modulo p^a and 0 modulo the prime-to-p part of its order). Its image in Q is unchanged. This proves L2 by contradiction.

First, any extension satisfying L1,L2 has no nontrivial normal subgroup A disjoint from K. Otherwise pi(A) is a nontrivial normal subgroup of Q. It intersects W nontrivially: disjointness would imply [pi(A),W]=1 and C_Q(W)=W by faithfulness, a contradiction. Thus L_0=A intersect pi^(-1)(W) is nontrivial normal and maps isomorphically to an H-submodule W_A of W. Choose an H-invariant complement W_B. Then G=L_0 semidirect pi^(-1)(W_B semidirect H), since the latter group intersects L_0 trivially and their images span Q with K contained in the latter. For maximal p-power x, write x=l y according to this semidirect product; y is a p-element since the projection is a homomorphism. The second factor is proper and contains the preimage of H, so y^m=1. The conjugation action on L_0 corresponds to h on W_A; the norm sum of the m conjugates of l is zero because (pi(l),h)^m=1 in Q. Hence x^m=1, contradiction.

Now choose N maximal by inclusion among normal subgroups contained in K such that exp(G/N)_p=p^a. Write G_*=G/N and K_*=K/N. Every nontrivial G_*-normal subgroup in K_* lowers the p-part in the quotient, by maximality. K_* is nontrivial by L1. If two distinct minimal normal subgroups M_1,M_2 lie inside K_*, they intersect trivially, and G_* embeds in G_*/M_1 x G_*/M_2. This contradicts the loss of the p^a part in both quotients. Thus there is exactly one minimal normal subgroup M in K_*. By the preceding paragraph every minimal normal subgroup meets K_*, so is contained in it. Therefore G_* is monolithic and every nontrivial normal quotient loses the p^a part. For every maximal p-power x in G_*, x^m is a nontrivial member of M, and its normal closure is M. In particular M is generated by these p-power witnesses. If M is abelian it is elementary abelian of characteristic p; otherwise it is a direct power of one nonabelian simple group.

If K has a normal p-complement O=O_{p'}(K), O is characteristic in K and normal in G. Factoring a normal p'-subgroup preserves the p-part of the exponent since every p-element maps injectively. Applying this to ON/N in G/N shows O<=N by maximality, so K_* is a p-group and d(K_*)<=d(P) for a Sylow p-subgroup P of K.

If K_* is a p-group, M is elementary abelian p and K_* acts trivially on M: use the nonzero fixed space of the normal p-group on the irreducible G_*-module M. Suppose M is not contained in Phi(G_*). Choose a maximal subgroup J missing M; then G_*=M semidirect J (M intersect J is normal, by M abelian and minimal). C_J(M) is normal in G_* and disjoint from M, hence trivial by monolithicity. Consequently C_{G_*}(M)=M, forcing K_*=M. But then W acts trivially on this irreducible elementary abelian kernel by the same normal-p fixed-space argument in Q, contradicting section 4. Thus M<=Phi(G_*). This is a necessary Frattini obstruction, not a claim that every p-Frattini extension is exponent-critical.

## 6. Concrete ASL2(4) p-kernel size bound

Take V=F_4^2, H=SL_2(4) isomorphic to A_5, and t=2 (the critical example of Proposition 3.1 in arXiv:1410.7569). Suppose K is a 2-group, or more generally has a normal 2-complement. Apply section 5; the reduced kernel K_* is a 2-group. Section 4 gives d(K_*)>=4, because the orders of GL_d(2) for d=1,2,3 are 1,6,168, not divisible by 5. Also h=1 for maximal witnesses, so x^2 is in K_* and has order 2^(a-1)>=4, implying exp(K_*)>=4.

Claim |K_*|>=64. If |K_*|<=32, the dimension bound and exponent bound leave only |K_*|=32, d(K_*)=4, |Phi(K_*)|=2 (d=5 at order 32 would be elementary abelian). The faithful A_5 action on K_*/Phi(K_*) is irreducible: any proper nonzero invariant subspace and quotient have dimension at most 3 and their actions are trivial by simplicity and the GL orders; the remaining block-unipotent group is a 2-group, contradicting faithfulness. Thus the normal 2-group W acts trivially on this quotient.

If K_* is abelian, the squaring map K_*/Phi(K_*) -> Phi(K_*) is a nonzero H-equivariant linear map to the trivial 1-dimensional module (exp>=4), contradicting irreducibility. If K_* is nonabelian, its commutator subgroup equals Phi(K_*), which is central of order 2. The nonzero alternating commutator form on the four-dimensional quotient has invariant radical, hence zero radical. K_* is extraspecial. Every automorphism of K_* acting trivially on K_*/Phi(K_*) is inner: it is determined by a linear functional K_*/Phi(K_*) -> Phi(K_*), and every such functional is realized by conjugation via the nondegenerate commutator form. So Out(K_*) -> GL_4(2) has trivial kernel. But W acts trivially on the quotient while section 4 requires its outer action nontrivial. Contradiction.

Consequently for such a crown with a 2-nilpotent kernel, |K|_2>=64, and |G|>=64*|Q|=983040 (|Q|=16^2*60=15360). This is a conditional size bound for this particular crown and kernel type, not a lower bound for all counterexamples to 20.49.

## 7. Evidence, limits, and handoff

Arithmetic sanity check: python3 Lucchini/Research/crown_outer_action_check.py, executed with Python 3.13.5, output: periodic checks=3492; GL_d(2) orders=[1, 6, 168, 20160]. This checks the periodic triangular-sum identity in exhaustive scalar cases p=2,L=1,2,4 and p=3,L=1,3, with n=1,p,p^2, plus 50 deterministic random scalar sequence pairs each for (p,L)=(2,8),(3,9),(5,5). It does not enumerate finite groups or prove the group-theoretic lemmas.

No Lean/Lake/Elan/GAP installed in the local environment; git ls-remote https://github.com/porarrirr/lucchini-20-49 HEAD failed DNS. Cannot run full scripts/verify.py locally, so no PR before the AGENTS.md verification requirement. Target, Result, graph and status remain unchanged. The first remaining obligation of this route is to exclude or construct p-critical monolithic extensions with an outer action containing the indicated crown and, for p-group kernels, a Frattini socle. In the ASL2(4) case the smallest remaining 2-group kernels have order at least 64; investigate their possible H-actions on Frattini and deeper layers, and whether the unique minimal normal subgroup can be reached by maximal powers only above full-rank W-elements. For non-p-group kernels the nonabelian monolithic socle or faithful action on a split abelian socle needs further analysis.

Next commands on a configured checkout: python3 Lucchini/Research/crown_outer_action_check.py; lake exe cache get && python3 scripts/verify.py. Independent mathematical review and Lean formalization remain necessary. No claim of proving or refuting 20.49.
