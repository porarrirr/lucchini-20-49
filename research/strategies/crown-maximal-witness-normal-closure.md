# Maximal prime-power witnesses and monolithic crown extensions

Issue #3, parent #1, graph node `target`. Mathematical research / exploration. Paper proof candidates; the elementary Lean candidate is kernel-checked, while independent mathematical review remains required. Related work: [crown deficit](https://github.com/porarrirr/lucchini-20-49/blob/2863e27be33b91227049643447468d09e65976fe/research/strategies/abelian-crown-exponent-deficit.md), [Sylow power obstruction](https://github.com/porarrirr/lucchini-20-49/blob/e911cbcb3f4c7919ea1a33dea69bf9ff0ff29779/research/strategies/sylow-power-obstruction.md), PR #9, and the concurrent dot-monolithic-p-core task (#3). The monolithic reduction below permits arbitrary kernels, not only p-groups. Overlap with concurrent work is possible.

## 1. Local hypothesis and power-loss subgroup

Let pi:G -> Q=W semidirect H be an epimorphism of finite groups, W=V^t, t>=2, V a nonzero faithful irreducible F_p H-module, and K=ker pi. Write D=End_H(V), a=v_p(exp G), m=p^(a-1). Assume a>=1 and the following local condition:

(L) for every proper subgroup B of Q containing H, v_p(exp pi^(-1)(B))<a.

All exponent-minimal G with such a crown quotient satisfy (L): every q-element of Q, q!=p, is conjugate into H by Schur-Zassenhaus (or coprime averaging), so the preimage of B contains conjugates of maximal q-power witnesses in G; it must therefore miss the full p-part. In particular v_p(exp Q)<a: use the one-coordinate crown B, which has exp B=exp Q (Q embeds subdirectly in (V semidirect H)^t), and lift a maximal p-element of B to a p-element in its preimage. Thus a>=2.

Define T=T_p(G)=< x^m : x in G, x has order p^a >. This is a characteristic nontrivial subgroup of G. For any normal subgroup N of G,

    v_p(exp(G/N)) < a  iff  T <= N.                 (1)

Indeed the forward implication follows by taking the images of witnesses. Conversely every p-element of G/N lifts to a p-element of G: take the p-part of an arbitrary lift, by a power congruent to 1 modulo the order of the image. If an image had order p^a, its p-element lift would have order p^a and its m-th power would have nontrivial image. This proves (1). In particular T<=K. Do not assume T is a p-group for arbitrary K.

## 2. Every normal subgroup outside K contains T

Theorem. Under (L), if N normal in G and N is not contained in K, then T<=N (equivalently G/N loses the maximal p-power).

Proof. J=pi(N) is nontrivial normal in Q. If J intersect W were trivial, [J,W] would be trivial, since it lies in both normal subgroups. Faithfulness gives C_Q(W)=W, forcing J=1, contradiction. Thus J intersect W is a nonzero H-submodule of the semisimple H-module W. Choose a simple submodule U within it and an H-invariant complement W0 to U in W (semisimplicity of W, not of the whole group algebra, is sufficient). The subgroup B=W0 semidirect H is proper, and BJ=Q. Consequently M=pi^(-1)(B) satisfies MN=G, so M surjects onto G/N. By (L), the p-part of exp(G/N) divides the strictly smaller p-part of exp M. Apply (1).

Corollary: every minimal normal subgroup of G lies in K, since if it were not, it would contain the nontrivial subgroup T<=K and hence would equal T, a contradiction. More generally, every normal subgroup disjoint from T lies in K. No assumption that K is abelian, a p-group or soluble is used.

## 3. Reduction to a monolithic extension, preserving the full local condition

Choose L maximal among the normal subgroups of G not containing T. Such an L exists since T!=1 and G is finite. By section 2, L<=K. Put G'=G/L, K'=K/L and T'=TL/L. Then:

* G' still surjects onto Q; the p-part of exp G' equals p^a by (1).
* (L) survives, since the preimage of each B in G' is the image of its preimage in G and cannot have larger exponent.
* Every nontrivial normal subgroup R/L of G' contains T', by maximality of L. Thus G' has unique minimal normal subgroup T', contained in K'. By the p-element lifting argument in (1), T'=T_p(G').
* If K is a p-group then so is K'. In that case the exponents at all q!=p are unchanged by quotienting L (a q-element maps injectively), hence exp G'=exp G. If G was exponent-minimal, G' is exponent-minimal as well: the preimage of an exponent-full proper subgroup would be an exponent-full proper subgroup of G. Since G' still has the 3-generator quotient Q, it would be a counterexample to 20.49. In particular a least-order counterexample with p-group kernel is already monolithic (L=1).

For arbitrary K, G' may lose odd prime-parts and need NOT be a counterexample. The correct global sufficient obligation is to rule out monolithic extensions satisfying (L) and the critical crown hypotheses, without assuming G' is exponent-minimal. Conversely any counterexample yields such an extension, so this is a genuine one-way reduction of the general exclusion problem.

In a monolithic extension, the unique minimal normal subgroup T' is either elementary abelian of characteristic p (it contains elements of order p), or a direct product of isomorphic nonabelian simple groups. In the latter case the centralizer of T' is normal and intersects T' trivially, so it is trivial, and G' embeds into Aut(T'). This is a structural dichotomy, not an exclusion.

## 4. Two commuting normal p-subgroups cannot cover two independent crown copies

Under (L), suppose A1,A2 are commuting normal p-subgroups of G and their images contain independent irreducible H-submodules U1,U2 of W. A change of D-linear coordinates on the multiplicity space puts these copies into positions 1 and 2. For any maximal p-element x write pi(x)=(v,h), v=(v1,...,vt). The preimage of a proper coordinate-deleted subgroup has smaller p-exponent; in particular v1,v2 are nonzero. Choose n_i in A_i with images equal to -v_i in coordinate i and zero elsewhere. Since A1 A2 is a normal p-subgroup, x n1, x n2 and x n1 n2 are p-elements. Their images have a zero coordinate, so each has m-th power 1.

Define the ordered norm N_x(n)=x^(-m)(xn)^m. It lies in A_i for n in A_i and N_x(n1 n2)=N_x(n1)N_x(n2): the conjugated factors from A1 commute with those from A2. Each of N_x(n1), N_x(n2) equals x^(-m), whereas N_x(n1 n2) also equals x^(-m), forcing x^m=1, a contradiction.

In particular every normal abelian p-subgroup A has pi(A) of multiplicity at most one. Indeed pi(A) is contained in W: the normal p-subgroup O_p(H) acts trivially on the irreducible F_p-module V (its fixed points are nonzero and H-invariant), so faithfulness gives O_p(H)=1. If pi(A) contains two copies, take A1=A2=A in the preceding proof, choosing the two independent copies. For P=pi^(-1)(W) a p-group, this yields |P:A|>=|V|^(t-1) for every normal abelian subgroup A of G contained in P.

If such an A is elementary abelian and pi(A)!=0, then dim_Fp A>=m. To see this, choose a single coordinate cancellation n as above. From (xn)^m=1 obtain N_x(n)=x^(-m)!=1 in A. Conjugation alpha by x on A has alpha^m=1 since x^m belongs to the abelian group A. The norm on A is the nonzero linear operator 1+alpha+...+alpha^(m-1)=(alpha-1)^(m-1), by the characteristic-p polynomial identity. Thus alpha has a Jordan block of size m, proving the dimension bound. This does not exclude a sufficiently large indecomposable A.

## 5. Upper central layers must stay below the kernel when s=1

Assume K is a p-group, P=pi^(-1)(W), and that every maximal p-element x lies in P. The latter holds in the usual critical crown case s=dim_D H^1(H,V)=1 by the prior cocycle-evaluation bound. Let Z_i(P) be the upper central series, Z_0=1. Then

    Z_(p-1)(P) <= K.

Proof. Otherwise pi(Z_(p-1)(P)) is a nonzero H-submodule of W, as Z_(p-1)(P) is characteristic in normal P. Choose coordinates with one simple copy in that image. For a maximal x in P choose n in Z_(p-1)(P) with image canceling exactly the first coordinate of pi(x). Both n and xn project into proper coordinate-deleted subgroups (t>=2), so n^m=(xn)^m=1. But <x,n> is of nilpotency class at most p-1. Indeed its image modulo Z_(p-1)(P) is cyclic; its commutator subgroup lies in [Z_(p-1)(P),P]<=Z_(p-2)(P), and subsequent commutators descend the upper central series until gamma_p=1. A finite p-group of class <p is regular, and its elements of order dividing m form a subgroup (Hall; https://encyclopediaofmath.org/wiki/Regular_p-group). Since n and xn are in that subgroup, so is x=(xn)n^(-1), contradiction.

In the monolithic p-kernel case with maximal witnesses in P, T'=T_p(G') is elementary abelian, centralized by P' (a normal p-group acts trivially on any simple module in characteristic p), and lies in Phi(P') since a>=2 and it is generated by p-th powers in P'. Therefore it lies in Phi(G') as well: if a maximal subgroup M supplements Phi(P'), then P'=(M intersect P')Phi(P') implies P'<=M, a contradiction. This describes the remaining non-split extension, rather than ruling it out.

## 6. Exact converse under extra hypotheses

Suppose K is a p-group, d(Q)=3, and H has no proper subgroup realizing the entire prime-to-p part of exp H (e.g. A5 with p=2: a proper subgroup with both primes 3 and 5 would have order divisible by 15, impossible by the subgroup structure of A5). Strengthen (L) to all proper B<=Q projecting onto H. This strengthened condition holds for every exponent-minimal G here: each q!=p maximal witness projects to a q-element; any such B surjecting onto H has its q-part of exp B equal to that of H, because its kernel is a p-group, so its preimage has all the prime-to-p exponent. Hence it must lose p.

Conversely, if such an extension satisfies the strengthened condition, every exponent-full subgroup S<=G projects onto H (its prime-to-p exponent survives projection to H, and that exponent is full by the p-group kernel), so pi(S) must be Q; otherwise S is contained in a p-deficient preimage. Therefore d(S)>=3. This yields an actual counterexample. The strengthened condition survives the monolithic quotient in section 3, so for this family the counterexample search is exactly reducible to monolithic p-kernel extensions. The hypothesis on H is indispensable to this converse; no general converse is asserted.

## Verification / handoff

No GAP search performed and no claim of novelty in the literature. A Lean candidate `Lucchini/Research/MaximalWitnessNormalClosure.lean` formalizes only the elementary power-kernel step with a p-lifting hypothesis explicit; it does not formalize the crown or monolithic arguments. Follow-up verification with Lean v4.36.0 passed `lake build Lucchini.Research.MaximalWitnessNormalClosure`, `python3 -m unittest discover -s tests`, kernel replay of every project module with `leanchecker`, and the audit/report stages of `scripts/verify.py`. On macOS the unmodified verifier's concurrent replay can terminate with SIGSEGV, so local replay was checked module by module; this does not change or weaken the kernel checks. No changes to fixed Target, Result, proof graph, toolchain, or active route. Obtain independent mathematical review in #5. First unresolved mathematical goal: eliminate monolithic extensions satisfying (L), especially nonabelian unique minimal normal subgroup or the noncentral higher layers of a p-core above its Frattini socle.
