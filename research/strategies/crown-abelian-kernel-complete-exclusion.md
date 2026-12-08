# Excluding nonsplit abelian-kernel extensions of critical abelian crowns

Issue #3, parent #1; mathematical research, exploration. Related: PR #8 and the earlier witness-rank note at commit 2863e27be33b91227049643447468d09e65976fe. Parallel coordinate-collection work in #3 also addresses multiplicity >=3; the additional point here is the entire critical multiplicity-2 case using the first-cohomology half-dimension bound. Paper proof, not Lean-verified or independently reviewed.

## Statement

Let G be finite and exponent-minimal (no proper subgroup of equal exponent). Suppose pi:G -> Q=V^t semidirect H is onto, where V is a faithful irreducible F_p H-module, t>=2, D=End_H(V) is a finite field, r=dim_D V, s=dim_D H^1(H,V), and t+s>r, t<=r. These last two inequalities are the standard abelian critical crown conditions for a 3-generated CIG quotient. Put K=ker(pi) and P=pi^{-1}(V^t).

Then K cannot be an abelian p-group with [P,K]=1. In particular K cannot be an elementary abelian minimal normal subgroup of G (of ANY characteristic). Splitting is not assumed. More generally the multiplicity >=3 part below does not require irreducibility or the critical inequalities.

Sources: Detomi–Lucchini–Roney-Dougal, Coprime invariable generation and minimal-exponent groups, arXiv:1410.7569, sections 2,4,5 (https://arxiv.org/abs/1410.7569), and Guralnick–Hoffman, The first cohomology group and generation of simple groups, in Groups and Geometries (1998), Theorem 1 (https://research.birmingham.ac.uk/en/publications/the-first-cohomology-group-and-generation-of-simple-groups/): for a faithful irreducible module over a field, dim H^1 <= dim V/2. Apply this over D: V is irreducible and faithful over D since any D-linear invariant subspace is also F_p-linear, and the additive cocycle and coboundary spaces are the same.

## 1. Witness localization

Write e(G)=exp(G), a=v_p(e(G)), m=p^(a-1). Every subgroup B of Q containing a complement to V^t meets every conjugacy class of q-elements of Q for q!=p. Indeed Schur–Zassenhaus in V^t semidirect <h> conjugates a q-element with H-component h into the complement; conjugate complements give the same conclusion here for the standard complement and for complements in any quotient V semidirect H used below. Consequently the preimage of such B realizes every non-p prime-power part of e(G), by lifting the conjugator of a maximal q-power witness in G. The same reasoning applies to the preimage of a complement in any quotient of Q of the form V semidirect H.

The subgroup V in the first coordinate semidirect H has exponent e(Q), since Q embeds in (V semidirect H)^t and projects onto each coordinate. Its preimage is proper. Therefore v_p(e(G))>v_p(e(Q)); otherwise that preimage realizes the p-part by surjection, and the other prime-parts by the preceding paragraph. In particular a>=2, m>=p, and p divides |K|. For any proper subset S of the coordinate set, define B_S=(direct sum of V_i for i in S) semidirect H. Every p-element of pi^{-1}(B_S) has order dividing m: a maximal p-power witness there would contradict exponent-minimality.

## 2. Class-two collection excludes t>=3

Assume K is an abelian p-group and [P,K]=1. Since P/K is abelian, [P,P]<=K<=Z(P), so P has class at most two. Take a p-element x of order p^a. Write pi(x)=(v_1,...,v_t;h), where h is a p-element. Choose u_i in P lifting the single-coordinate vector v_i, and y lifting (0,h), so x=u_1...u_t y (absorb the discrepancy in K into y). For S subset of the coordinates let x_S=(product of u_i for i in S in increasing order)y. Each x_S is a p-element: its image is in V^t semidirect <h>, a p-group, and K is a p-group. For proper S, x_S^m=1 by section 1.

Write u_{ij}=y^j u_i y^{-j} for 0<=j<m, and U_i=product_{j=0}^{m-1} u_{ij}. Expanding the m-th power gives x_S^m=(product over j, then i in S of u_{ij})y^m. Reorder the rectangular word by i, then j. All commutators in P are central in P, so each inverted pair with coordinate labels i<k contributes one central commutator or its inverse. The product C_{ik} of these factors depends only on i,k and is independent of S containing both. Thus

    x_S^m = (product_{i in S} U_i)(product_{i<k in S} C_{ik}) y^m.

No assumption that y centralizes K is used: the reordering takes place entirely to the left of y^m, with no commutator moved across y^m. For t>=3, all empty, singleton and pair subsets are proper. Their equations successively imply y^m=1, U_i=1 and C_{ik}=1. The formula for the full subset then gives x^m=1, a contradiction. This works for arbitrary abelian p-group K centralized by P, not merely elementary abelian K.

## 3. Critical t=2: finish via H^1 bound

Suppose t=2. Guralnick–Hoffman gives 2s<=r. Since t+s>r and 2<=r, integer arithmetic forces r=2 and s=1: r<4, and r=3 would force s<=1, contrary to 2+s>3.

For any maximal p-power witness x, write pi(x)=(v_1,v_2;h). If h!=1 then faithfulness gives nonzero (h-1)V. Since dim_D V=2, the two vector classes in V/(h-1)V are linearly dependent. Choose (c_1,c_2) != (0,0) with c_1 v_1+c_2 v_2=(h-1)z for some z in V. The map f:Q -> V semidirect H given by ((w_1,w_2),k) -> (c_1 w_1+c_2 w_2,k) is surjective. The set {((k-1)z,k):k in H} is a complement (a conjugate of the standard complement). The preimage in G of this proper subgroup contains x and realizes all non-p prime-powers by section 1, contradicting exponent-minimality. Hence h=1.

Now x=u_1 u_2 in P, with each u_i projecting into its coordinate (absorb any K discrepancy in one factor). Both u_i^m=1. Also u_i^p in K<=Z(P), so [u_1,u_2]^p=1. The class-two power formula yields

    (u_1 u_2)^m = u_1^m u_2^m [u_2,u_1]^(m(m-1)/2).

For odd p the commutator factor vanishes since p divides m(m-1)/2. For p=2 it vanishes whenever 4 divides m. In fact s=1 implies 2 divides |H| (otherwise averaging a cocycle gives H^1=0). Cauchy's theorem gives an involution k in H; faithfulness gives a vector w with (1+k)w != 0. Then (w,k) in V semidirect H has order 4, so v_2(e(Q))>=2. Strict deficit from section 1 forces a>=3, hence 4 divides m. Thus also in characteristic 2, x^m=1, contradicting maximality.

## 4. Irreducible elementary abelian kernel corollary

If K is elementary abelian of characteristic q different from p, section 1 already gives a contradiction (p divides |K|). If K is elementary abelian of characteristic p and minimal normal in G, conjugation makes it an irreducible F_p[Q]-module. The normal p-subgroup V^t of Q acts trivially: its fixed space is nonzero by orbit counting on the finite set K (number of fixed points is divisible by p and includes 0), and is Q-invariant by normality, hence all of K by irreducibility. This proves [P,K]=1 and applies sections 2–3. Neither centrality in G nor splitting is required.

## Remaining obligation and handoff

A minimal-exponent 3-generated G has a critical abelian crown quotient by the cited CIG theory. The above rules out the case that its kernel is abelian minimal normal, and more broadly abelian p-group kernels centralized by the inverse image of the base. It does not establish that some critical crown epimorphism has such a kernel. In particular, one cannot simply induct on a chief series of K, since exponent-minimality need not descend to quotients. Nonabelian kernels and abelian kernels with nontrivial base action remain. First unresolved goal: control that base action or the structure of K in an exponent-minimal group.

No change to Target, Result, graph or active route. No Lean declarations asserted. Local git DNS resolution failed; neither Lean nor Lake is installed, so the project verifier cannot run here. No PR opened before the AGENTS.md verification requirement. Next on a configured checkout of this branch: lake exe cache get && python3 scripts/verify.py; independent mathematical review of sections 2–3, then formalization. 
