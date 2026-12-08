# Class-two collection excludes elementary-abelian extensions of critical abelian crowns

Refs #1, #3 and PR #8. Mathematical research, exploration only. Paper proof; not a Lean declaration. Base 5e19a3f589bed4d0ae6269dc0996408eebb905f8.

## Statement

Call a finite group exponent-minimal if no proper subgroup has its exponent. Let G be exponent-minimal and let pi:G -> Q=V^t semidirect H be surjective, where V is a nonzero faithful irreducible F_p[H]-module, H acts diagonally, and d(Q)=3>d(H). Put K=ker pi, U=pi^{-1}(V^t), P a Sylow p-subgroup of G, and W=P intersect U. The following are proved below.

(A) If t>=3 then W cannot have nilpotency class at most 2.

(B) If [W,P intersect K]=1 then no such G exists (for any t). In particular this excludes *all* extensions of a critical abelian crown by an elementary abelian minimal normal subgroup of the same characteristic, split or nonsplit. More generally, for t=2 and W of class at most 2 the only case not excluded by the argument is p=2 with a maximal-order p-element mapping into V^2 and the centrality assumption failing.

This is a conditional obstruction on the kernel, not a proof of the conjecture. A crown quotient of a smallest counterexample need not have a minimal normal kernel.

## Exponent bookkeeping

Write e_p(X) for the p-part of exp(X). The exponent of Q is exp(V semidirect H), since Q embeds into (V semidirect H)^t and surjects onto a coordinate. The crown formula (below) gives t>=2. Every subgroup B of Q isomorphic to V semidirect H with index a power of p has a proper preimage in G. More generally, for ANY proper B with p-power index, the preimage contains a Sylow ell-subgroup of G for every ell != p. By exponent minimality its p-exponent is strictly below e_p(G). Thus, putting m=e_p(G)/p, all p-elements in all such preimages have m-th power 1. The coordinate copies show e_p(Q)<=m, so m>=p. Choose a p-element y of order pm in P.

## Exact collection identity

The image of P is a Sylow p-subgroup of Q and contains the normal p-subgroup V^t. W maps onto V^t. Write pi(y)=(v_1,...,v_t,h) and choose x in P lifting (0,...,0,h) and w_a in W lifting the vector supported at a with value v_a. Indeed (0,h) lies in pi(P) since the vector part lies in V^t. Absorb the discrepancy in P intersect K into w_1 so that y=w_1...w_t x. The lift x has x^m=1. For each a, w_a x has m-th power 1 because its image is in the one-coordinate subgroup. These subgroups have index p-power and are proper.

Suppose W has class at most 2, so its commutators are central in W. Define w_{a,i}=x^i w_a x^{-i} for 0<=i<m. Use [u,v]=uvu^{-1}v^{-1}; uv=[u,v]vu. Expanding the power of y and moving factors so that they are grouped by a, without changing their within-coordinate order, gives

    y^m = (product over a<b of C_{ab}) (product over a of P_a) x^m,
    P_a = product_{i=0}^{m-1} w_{a,i},
    C_{ab} = product_{0<=i<j<m} [w_{b,i},w_{a,j}].

Each P_a=(w_a x)^m x^{-m}=1, so y^m=product C_{ab}. For t>=3, applying the same formula to w_a w_b x gives (w_a w_b x)^m=C_{ab}=1, as its image is supported on two coordinates and belongs to a proper p-power-index subgroup. Therefore y^m=1, contradiction. This proves (A), without any splitting or kernel-centrality assumption.

## Two coordinates: alternating cross term

Now t=2, still assuming W of class at most 2. For fixed x lifting (0,h) define C(w_1,w_2)=product_{i<j}[x^i w_2 x^{-i},x^j w_1 x^{-j}], on the preimages in W of the first and second coordinate. Class-two commutator identities make C a homomorphism separately in each argument, with image in the abelian group [W,W]. The collection identity says C(w_1,w_2)=(w_1 w_2 x)^m. If either argument lies in P intersect K, this power is 1 by the one-coordinate subgroup test. Therefore C descends to an F_p-bilinear map F_h:V x V -> [W,W][p] (use additive notation for the elementary abelian p-torsion in the abelian derived group), independent of the chosen lifts w_a. The lift x remains fixed.

Put D=End_H(V), a finite field by Schur's lemma and Wedderburn's theorem. For every lambda in D the graph subgroup { (v,lambda v,k):v in V,k in H } is proper of p-power index. Consequently F_h(v,lambda v)=0. Polarizing first with lambda=1 proves alternation; polarizing with general lambda gives F_h(v,lambda w)=F_h(lambda v,w).

For any crossed homomorphism delta:H->V, the subgroup {(delta(k),v,k):v in V,k in H} is proper of p-power index, as is its coordinate swap. Therefore F_h vanishes in either argument on E_h={delta(h):delta in Z^1(H,V)}, a D-subspace containing (h-1)V (principal cocycles). Thus F_h factors through the exterior square over D of V/E_h, viewed as an F_p-space in the target. In particular if dim_D(V/E_h)<=1 then F_h=0. Equivalently one can use bilinearity and the graph identity directly for D-dependent cosets.

If h=1 choose x=1. Then C(w_1,w_2)=[w_2,w_1]^{m(m-1)/2}. Since w_1^m=w_2^m=1 and W has class two, [w_2,w_1]^m=1. For odd p the exponent m(m-1)/2 is divisible by m, hence C=1. If [W,P intersect K]=1, then W has class at most two and each w_a^p lies in P intersect K, so every commutator has order dividing p. In this case C=1 also for p=2 whenever m>=4. The exceptional combination p=2,m=2 is handled below.

## Critical crown dimensions

Let r=dim_D V and s=dim_D H^1(H,V). The crown generation formula (Detomi-Lucchini-Roney-Dougal, arXiv:1410.7569v1, Theorem 2.1) is d(Q)=max(d(H),1+ceil((t+s)/r)) for a nontrivial faithful irreducible module. The Aschbacher-Guralnick inequality s<r (Theorem 2.2 there) gives t>=2. If H=1 then V has F_p-dimension one by irreducibility, d(Q)=t=3, already covered by (A).

For H nontrivial and t=2, the formula and d(Q)=3>d(H) imply r<2+s. Guralnick-Hoffman, The First Cohomology Group and Generation of Simple Groups, Theorem 1 (Groups and Geometries, 1998), gives dim_{F_p} H^1(H,V)<=dim_{F_p}V/2, i.e. s<=r/2. Hence r<4, and integrality in r<2+s in fact gives r<=2 (r=3 would require s>=2, impossible). For r=1 the exterior square already vanishes for all h. For r=2 and h!=1, faithfulness gives (h-1)V nonzero, so dim_D(V/E_h)<=1. Thus a maximal witness in the t=2 case would have h=1.

In the remaining case r=2, the generation formula requires s=1. Hence p divides |H|: otherwise averaging a cocycle over H shows H^1(H,V)=0. If p=2, there is an involution k in H. Faithfulness gives some v with (1+k)v!=0 in characteristic 2, so (v,k)^2=((1+k)v,1)!=1 in V semidirect H. Thus e_2(Q)>=4, hence m>=4. This rules out the exceptional m=2 case under the centrality assumption and completes (B).

## Minimal elementary abelian kernel

If K is elementary abelian of characteristic p and minimal normal in G, it is an irreducible F_p[Q]-module under conjugation, since K is abelian. The normal p-subgroup V^t of Q acts trivially on K: a finite p-group acting on the additive set K has number of fixed points divisible by p, including zero, so there is a nonzero fixed vector; normality makes the fixed subspace Q-invariant. Irreducibility forces the whole K to be fixed. Therefore U centralizes K, and the condition [W,P intersect K]=1 holds. No splitting assumption is used.

## Scope and next obligation

This complements PR #8: all same-characteristic elementary abelian minimal normal extensions of critical abelian crowns are excluded, and class-two restrictions for larger kernels are explicit. The first remaining obligation is to exclude or construct a minimal-exponent G with critical abelian crown quotient and larger kernel, for which [W,P intersect K] is nontrivial (t>=3 also forces W to have class at least 3). This does not show that every smallest counterexample has a crown quotient with elementary abelian kernel. No proof graph link, selected route, target or Result change.

References:
- Detomi, Lucchini, Roney-Dougal, Coprime invariable generation and minimal-exponent groups, Theorems 2.1, 2.2, https://arxiv.org/abs/1410.7569.
- Guralnick and Hoffman, The first cohomology group and generation of simple groups, Theorem 1, Groups and Geometries (Siena 1996), 1998. Bibliographic record https://research.birmingham.ac.uk/en/publications/the-first-cohomology-group-and-generation-of-simple-groups/ ; theorem text https://www.academia.edu/100276312/The_First_Cohomology_Group_and_Generation_of_Simple_Groups .

Verification limitation: no lean/lake/elan on local PATH; git ls-remote failed DNS resolution of github.com. No Lean/kernel check claimed. Before PR, checkout this branch in a configured environment, run lake exe cache get and python3 scripts/verify.py, and obtain independent mathematical review. No new Lean declaration.
