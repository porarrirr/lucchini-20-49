# Uniform exponent reduction for class-two selective kernels

Refs #3, #1, #18, #36, #51; graph node `target`, exploration. Role: mathematical research. Paper proof candidate, not Lean-verified. Unlike the earlier abelian-kernel reduction and the class-two pair test, this removes the unbounded exponent parameter for **all** class-two kernels over the fixed crown.

## 1. Exact general scaling lemma

Let R be a finitely generated free group, L=R/gamma_3(R), and T any subset of L invariant under conjugation by L. Write D_n=<t^n : t in T> (a normal subgroup). For every u in L and any positive even n,

    u^n in D_n  iff  u^2 in D_2.

There is no assumption that T is finite or that the abelianized test succeeds.

Proof: let A=Z^r for a free basis of R, and C=exterior^2 A. Embed L into the rational class-two BCH group V=(A direct_sum C) tensor Q, with group law v*w=v+w+[v,w]/2, where [(a,c),(b,d)]=(0,a wedge b). The free generators map to the standard basis of A, and their commutators to the standard exterior basis of C (choose commutator sign consistently). Injectivity follows from the free class-two normal form: the A coordinate gives the generator exponents, and if those are zero the C coordinate gives all commutator exponents. Denote the coordinate embedding by log; log(u^n)=n log(u).

Define J=span_Z{log(t): t in T} inside V. For t in T and r in L, log(r t r^-1)-log(t)=[log(r),log(t)], so conjugation invariance implies [log(t),log(r)] in J. By bilinearity [J,J] is contained in J and is central.

For even n the additive subgroup nJ is closed under BCH multiplication and inversion: the correction for n v,n w is n(n/2)[v,w] in nJ. Thus log(D_n) is contained in nJ. Conversely the central vector n[log(t),log(r)] is the log of a commutator of t^n and r, hence belongs to log(D_n). Given j=sum_i c_i log(t_i) with integer c_i, the product of t_i^(n c_i) has logarithm

    n j + (n^2/2) sum_{i<k} c_i c_k [log(t_i),log(t_k)].

Every correction term is a multiple of n[log(t_i),log(t_k)] and can be cancelled by multiplying by central elements of D_n (also for negative c_i). Hence n j belongs to log(D_n); in particular nJ is in the embedded group, without any integrality assumption on the individual half coordinates. Therefore log(D_n)=nJ. Since V is torsion-free, u^n in D_n iff log(u) in J, independently of positive even n. This proves the lemma. For odd n the correction need not be an integral multiple of n, so we do NOT assert the same equivalence for n=1.

## 2. Application to the precise #18 crown

Let Q=(F4^2)^2 semidirect SL2(4), with GOOD and forbidden B as in #18: good means a full-rank base element (order 2), and B contains all other 2-elements (orders dividing 4), including identity. Fix F=Z*C3*C5 -> Q with normalized generator x mapping to a good element, R=ker(F->Q), a finite-index free group. As in #18, R has rank 22529. Write L=R/gamma_3(R), and

    T = { image in L of f^4 : f in F, rho(f) in B }.

T is well-defined since q^4=1 for q in B. It is F-conjugation invariant, hence L-conjugation invariant. For a>=3 put n=2^(a-3) and m=4n=2^(a-1). Killing all forbidden m-th powers in the free class-two kernel is precisely killing D_n: the images of these powers are t^n. The subgroup D_n is F-normal. The quotient G_n=F/(preimage of D_n in R) is a finite extension of Q by a class-at-most-two 2-group: its finitely generated nilpotent kernel has exponent dividing 4n since 1 in B. More concretely, finitely many generator and commutator exponents modulo 4n suffice to bound its size, and its order is a power of 2.

Set u=image of x^4 in L. Then x^m survives in G_n iff u^n is not in D_n. If it survives, the order of x is exactly 2m (its square belongs to the kernel), all forbidden lifts have m-th power 1, and all 2-elements have order at most 2m. Thus the sufficiency argument of #18 gives a counterexample to 20.49. Conversely any selective extension by a class-at-most-two 2-kernel gives a normalized generating triple after taking an exponent-minimal full-exponent subgroup, as in #18. Its kernel is still class at most two. The resulting epimorphism from F kills gamma_3(R) and D_n, so nontrivial x^m requires survival in G_n.

For a>=4, n is even, and the lemma proves
    x^(2^(a-1)) survives in G_n iff x^8 survives in G_2.

Therefore existence of a selective extension of this crown with ANY class-at-most-two 2-kernel is equivalent to at least one of TWO finite decisions:

* a=3: x^4 survives in G_1 (kernel exponent divides 4);
* a=4: x^8 survives in G_2 (kernel exponent divides 8).

No need to consider larger exponents separately. If the a=4 test survives, extensions exist at every a>=4; if it vanishes, all a>=4 are excluded. Both tests must still be calculated. This is an exact reduction conditional on the normalized-triple and sufficiency arguments in #18, not an assertion that either test vanishes. It strengthens the unbounded class-two residual range of #51.

## 3. Finite additive formulation for the a>=4 test

For each q in B choose a lift h_q in F. Every lift is h_q r for r in R. In L choose ordered free generators r_i and central commutators c_j. Parametrize r by the integer exponents of these generators and commutators. The log of r is polynomial of total degree <=2 in those integers, by the BCH formula. Conjugation by h_q acts linearly on V: an automorphism of L extends by the images of the free generators and their Lie brackets to the rational free class-two Lie algebra, and agrees with the group automorphism on the generators. Writing (h_q r)^4 as h_q^4 times four conjugates of r, and applying BCH, shows its log is also degree <=2 (the bracket depends only on the linear A coordinates, not the quadratic central coordinates).

An integer-valued degree-at-most-two polynomial into a rational vector space has all its values on Z^d in the integer span of its samples at 0, e_i, 2e_i, and e_i+e_j (i<j). This follows by the Newton formula using 1, z_i, binom(z_i,2), z_i z_j; their coefficients are finite differences of those samples, including for negative integers. Thus J is generated by a finite explicit family of samples per forbidden q. Central-only variables are linear, and mixed terms involving them vanish. Work in doubled logarithm coordinates to use integer arithmetic throughout. Test log(x^4) in J by exact integer lattice membership (e.g. Smith/Hermite normal form); no enumeration over all elements of a huge finite class-two group is necessary. This does not guarantee practical memory use: the exterior-square rank alone is 253,766,656 for r=22529 (calculate r(r-1)/2); sparse certificates or a smaller representation are needed. The a=3 group membership requires separate handling of the half-bracket term; the pair-test strategy may apply.

## 4. Evidence and handoff

The companion script checks the scaling lemma in rank-two free class-two groups via exact finite Heisenberg quotients. For a seed family T consisting of all fourth powers and the conjugates of selected words, reducing coordinates modulo 4n loses no membership information because D_n contains the 4n-th powers of the two free generators and their central commutator. The images of all 4n-th powers generate precisely the central subgroup generated by z^(2n); conjugates of each seed power are generated using its two basic commutators. This is an auxiliary sanity check, not a crown computation or a GAP library search.

Python 3.13.5: PASS, 150 deterministic random seed sets, 18,750 word membership comparisons for n=2,4,8. Lean/Lake/Elan unavailable; git ls-remote failed (Could not resolve host: github.com). Repository cache/tests/verify.py not run; independent mathematical review required (#5). No formal declarations, proof graph links, target, result, or selected route changes.

First unresolved goal: decide membership of x^4 in D_1 and log(x^4) in J for this actual rank-22529 relation kernel. First command: python3 Lucchini/Research/class_two_exponent_scaling_check.py; then construct the actual Schreier basis and sparse doubled-log relation certificate for a=4. On a configured checkout run lake exe cache get, python3 -m unittest discover -s tests, and python3 scripts/verify.py. Do not merge until required checks/review pass. This does not address kernels of nilpotency class >=3 or other crowns.
