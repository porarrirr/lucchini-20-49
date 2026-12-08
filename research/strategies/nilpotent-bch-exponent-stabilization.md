# BCH stabilization for selective crown kernels of bounded nilpotency class

Refs #3, #1, #18, #54, #58, #59; graph node target, exploration. Mathematical research. Paper proof candidate, independent review pending; no change to Target, Result, graph or active route.

## 1. Statement

Let L be a finite-rank free nilpotent group of class at most c, and S a conjugation-invariant subset of L containing every 2^h-th power in L for a fixed h>=0. Let D_n=<s^n : s in S>, for n a power of 2. For every t in L, the truth of t^n in D_n is independent of n once v_2(n)>=k_c. One can take k_1=0, k_2=2, k_3=3, and for c>=4 take k_c=floor(log_2(c-1))+5. The class-two bound is deliberately weaker than #59's exact result k_2=1.

More precisely, in the rational Malcev Lie algebra extended to Q_2, set M=span_{Z_2}{log s:s in S}. For all n in the indicated range,

    t^n in D_n  iff  log(t) in M.

No assertion is made about varying c without bound.

## 2. Malcev topology and the conjugation estimate

Use the rational Malcev completion of L, embedded by log in its finite-dimensional nilpotent rational Lie algebra, and extend scalars to Q_2. Standard facts used are the BCH formula, exp/log bijections and Hall-Malcev normal coordinates of a free nilpotent group (see references below). In particular, a Hall basis b_1,...,b_d gives each element uniquely as b_1^e_1...b_d^e_d, with integer e_i. The same ordered coordinate map on Q_2^d is a homeomorphism to the Malcev group: its logarithm is triangular by commutator weight, with linear invertible diagonal blocks given by the corresponding basic commutators. Both maps are polynomial over Q_2, by the finite BCH formula and triangular inversion. Thus log L is bounded, being contained in the continuous image of Z_2^d. Its closure is compact. The Z_2-span M is a finitely generated closed lattice (a submodule of a bounded finite free Z_2-module); it is full rank since S contains the 2^h-th powers of all basis elements and log(b_i^(2^h))=2^h log b_i.

Write d_c=floor(log_2(c-1)) for c>=2. For s in S, A=Ad(s) preserves M by conjugation invariance of S. The operator A-I is nilpotent with (A-I)^c=0. As A=exp(ad log s), the finite logarithm identity gives

    ad(log s)=log A=sum_{i=1}^{c-1} (-1)^(i+1)(A-I)^i/i.

All the numerators preserve M, so [log s,M] is contained in 2^(-d_c)M. Linearity in s's logarithms gives

    [M,M] subset 2^(-d_c) M.

By induction, any iterated Lie bracket of j elements of M lies in 2^(-(j-1)d_c)M. No integrality of log L itself is assumed.

## 3. BCH becomes additive to first order

Let b_j be any upper bound on the negative 2-adic valuation of the coefficients in a fixed homogeneous degree-j Lie-bracket expression of BCH. For class three use b_2=1, b_3=2, from

    BCH(X,Y)=X+Y+[X,Y]/2+([X,[X,Y]]+[Y,[Y,X]])/12.

In general Dynkin's explicit formula gives b_j<=j+2 floor(log_2 j): its terms have denominators dividing a product of a block count (<=j), the total degree j, and factorials of nonnegative block lengths with sum j. The valuation of the factorial product is at most j. Terms with zero iterated brackets can be ignored. This coarse bound is independent of the rank. Therefore if

    (j-1)(k_c-d_c) >= b_j+1    (2<=j<=c),

all nonlinear terms in BCH of X,Y in nM lie in 2nM. The displayed k_c choices satisfy this: for class two d_c=0; class three d_c=1; in the general case j+2 floor(log_2 j)+1 <=5(j-1). For c=1 BCH is exactly addition.

The same calculation with X,Y in 2^i nM gives nonlinear terms in 2^(2i+1)nM. Thus exp(nM) is a compact subgroup and multiplication on each successive layer 2^i nM / 2^(i+1)nM is addition under log.

## 4. Exact closure and discrete membership

Let C_n be the topological closure of D_n inside the Q_2 Malcev group. Every generator s^n lies in exp(nM), hence C_n is contained there. Conversely select finitely many log(s) generating M as Z_2-module. For any X in nM, choose a product of their n-th powers whose logarithm equals X modulo 2nM (coefficients reduced modulo 2). The error after left or right division lies in exp(2nM), since inverses correspond to negation and BCH is additive modulo 2nM. At layer i correct the residual using a product of the (2^i n)-th powers of the same elements, obtaining a residual in exp(2^(i+1)nM). All correcting elements are in D_n. The sequence of partial products converges to exp X, so C_n=exp(nM).

It remains essential to justify descent to the discrete group. D_n is normal by conjugation invariance. Since S contains all 2^h-th powers, L/D_n has exponent dividing 2^h n. It is a finitely generated nilpotent group of finite 2-power exponent, hence a finite 2-group (successive lower central factors are finitely generated abelian of bounded exponent). If g in L is a limit of elements of D_n, their Hall normal coordinates converge 2-adically to those of g. Eventually all corresponding integer coordinates agree modulo 2^h n. Since each b_i has order dividing 2^h n in L/D_n, these elements and g have identical images there. Thus D_n=C_n intersect L. Finally log(t^n)=n log t, so t^n in D_n iff n log t in nM iff log t in M. This proves stabilization.

The p-adic closure step is not a claim about arbitrary discrete power subgroups; the all-2^h-powers assumption is used to ensure that D_n is closed in the induced topology.

## 5. Application to the SL2(4) crown

Use exactly #18/#59's marking F=Z*C3*C5 -> Q=(F4^2)^2 semidirect SL2(4), kernel R free of rank 22529, distinguished generator x mapping to a full-rank translation, B the forbidden 2-elements (including identity). For fixed c let L=R/gamma_(c+1)(R), and S={image of f^4 : f in F and rho(f) in B}. Then S is invariant under conjugation by F, is contained in L since all forbidden elements have order dividing 4, and contains all fourth powers in L because identity belongs to B. Put t=image of x^4. For a>=3, n=2^(a-3), the universal quotient

    E_(a,c)=F/(gamma_(c+1)(R) <f^(4n):rho(f) in B>)

is finite, with 2-group kernel of class <=c and exponent dividing 4n by the finite-nilpotent-exponent argument above. A normalized marked selective witness survives exactly if t^n is not in D_n. Under the precise fixed-crown equivalence of #18 (still subject to independent review), a surviving witness gives a counterexample to 20.49. Therefore for each fixed c it suffices to test a=3,...,3+k_c. In particular for class three only a=3,4,5,6 (maximal witness orders 8,16,32,64). If all four membership tests are positive, all higher witness orders with kernel class <=3 are excluded. If any fails the corresponding finite universal quotient supplies the candidate refutation. This extends #59 to arbitrary fixed class; the exact class-two result of #59 still gives only two tests.

No global membership computation is performed here; the class-two tests remain open, and bounding c uniformly remains a separate obligation. The lattice criterion may be an alternative to high-exponent group collection, but a computable presentation of M from finitely many forbidden generators/coset tests is still needed. It is not assumed that the Lie lattice M is generated merely by the constant and single-generator tests; #58's higher support relations matter.

## 6. Exact regression and limitations

Python 3.13.5, exact arithmetic, no GAP library search. Run python3 Lucchini/Research/nilpotent_bch_stability_check.py. In UT4(Z/(2n)) for n=8,16,32, the script computes the entire normal closure of the n-th powers of 27 explicit or deterministic random seed sets by reachability under multiplication and conjugation by elementary transvections; independently computes the additive span of twice the logarithms of all conjugates modulo 4. It checks equality to the injective normalized coordinate set (2/n) log(D_n) mod 4 and checks random witness powers. All 81 comparisons, 3255 total subgroup elements, 3240 witness tests passed. These are finite matrix-model tests, not a proof of the general Malcev step, not an enumeration of all groups, and not a computation for Q.

References for standard inputs: E. I. Khukhro, p-Automorphisms of Finite p-Groups, chapter on the Baker-Hausdorff formula and nilpotent Q-powered groups (https://www.cambridge.org/core/books/abs/pautomorphisms-of-finite-pgroups/bakerhausdorff-formula-and-nilpotent-powered-groups/1A29355943B913F77F8F0EF2B0DE1292); Random Nilpotent Groups I, Hall-Malcev coordinates for free nilpotent groups (https://academic.oup.com/imrn/article/2018/7/1921/3001036). The finite BCH Lie polynomial theorem is also discussed in https://arxiv.org/abs/2005.00855.

Lean/Lake/Elan/GAP absent; git ls-remote failed DNS (Could not resolve host: github.com). Repository cache, tests and verify.py not run. No formal declaration, no graph edits. First unresolved mathematical goal: complete the two class-two global tests of #59, then the class-three four tests, or find a uniform class bound. First formal goal: establish the BCH lattice/closure lemma with explicit coordinates. Independent review #5 required, especially the Dynkin denominator bound and induced topology step.

Next commands from configured checkout:
    python3 Lucchini/Research/nilpotent_bch_stability_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not close #1/#3 or claim the conjecture solved.
