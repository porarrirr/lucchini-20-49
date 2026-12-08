# Sylow normalizer descent for arbitrary p-local crown obstructions

Mathematical research, refs #3 and #1 (graph node `target`, exploration). This supersedes the need to classify nonabelian monolith outer-coset profiles for the **minimal local obstruction** used in #22; it also applies with the maximal p-order held fixed. No selected route or formal dependency is claimed.

## 1. Setup

Fix a prime p, a finite group Q, and an epimorphism pi:G→Q of finite groups. Write K=ker pi and E_p(X) for the largest order of a p-element of X (including 1), equivalently the p-part of its exponent. Call G a local obstruction if

    E_p(pi^-1(B)) < E_p(G)    for every proper B<Q of p-power index.    (L)

This is the condition in #22 and follows for an exponent-minimal counterexample mapping onto Q. We minimize |G| over local obstructions for fixed Q,p; optionally also fix E_p(G). The arguments below preserve E_p(G) exactly, not merely up to a factor.

## 2. Main lemma: normalizer descent

**Claim.** If N◁G and pi(N) is a p-group, and P is a Sylow p-subgroup of N, then U=N_G(P) maps onto Q and E_p(U)=E_p(G). In fact U contains a Sylow p-subgroup of G. Consequently if G satisfies (L), the restriction pi|U satisfies (L) with exactly the same maximal p-order.

**Proof.** By the Frattini argument, G=N U: for every g∈G, the Sylow subgroup gPg^-1 of N is N-conjugate to P. The image of P is a Sylow p-subgroup of pi(N), hence pi(P)=pi(N). Since P≤U, pi(G)=pi(N)pi(U)=pi(U). Choose a Sylow p-subgroup S of G containing P. Normality of N gives S∩N◁S; it is a p-subgroup of N containing P, so S∩N=P. Thus S≤U, giving E_p(U)=E_p(G). For each B in (L), (pi|U)^-1(B)≤pi^-1(B), giving the strict inequality with the same right side. QED.

In a least-order local obstruction, U=G. In particular **every normal subgroup whose image is a p-group has a normal Sylow p-subgroup**. This includes K itself. If N≤K is a direct product of nonabelian simple groups with p dividing |N|, a Sylow p-subgroup of N is nontrivial and proper and cannot be normal: its projections onto the simple factors would be normal p-subgroups. Thus such N is impossible. If p does not divide |N|, the quotient by N instead preserves the p-order (see Section 4). This eliminates all nonabelian monolith types in the local minimization of #22, without CFSG or outer-coset order tables. It does not assert that the original globally exponent-minimal counterexample has the same property; the normalizer may lose prime-to-p exponent.

## 3. Stronger: the entire kernel is soluble

Now specialize to Q=W⋊H, W=V^t with V a nonzero faithful irreducible F_p H-module. This includes the critical crown of #18–#23. Set N=pi^-1(W). By Section 2, P∈Syl_p(N) is normal in G and pi(P)=W. The normal p-core O_p(H) acts trivially on V: its nonzero fixed space (a p-group acting in characteristic p) is H-stable, hence all V, and faithfulness forces O_p(H)=1. Consequently O_p(Q)=W and P=O_p(G).

Put T=G/P and A=N/P. Then T/A≅H and A is a p'-group. We claim A≤Phi(T), the Frattini subgroup. Suppose instead there is a proper subgroup D<T with DA=T (equivalently a proper supplement; if A is not Frattini-contained take a maximal subgroup not containing A). Let J be its preimage in G. J contains P, so its image contains W, and its image modulo W is H. Hence pi(J)=Q. Since [T:D]=[A:A∩D] is prime to p, J contains a Sylow p-subgroup of G and has the same E_p. Just as in Section 2, (L) descends to J, contradicting minimality. QED.

The Frattini subgroup of a finite group is nilpotent, and so A is nilpotent. Thus N is soluble (an extension of a p-group by a nilpotent p'-group), and K≤N is soluble. More explicitly the necessary structure is

    P = O_p(G), pi(P)=W,
    K∩P = Syl_p(K) ◁ G,
    K/(K∩P) ≅ A ≤ Phi(G/P), a nilpotent p'-group,
    (G/P)/A ≅ H.

The isomorphism K/(K∩P)≅A follows from N=KP: each n∈N has the same image as some element of P. All nonabelian composition factors of G therefore come from H, not the crown kernel. This is stronger than exclusion of a nonabelian monolith.

## 4. Faithful action on the Frattini quotient of P

A normal p'-subgroup L of G lying in K can be quotiented out while preserving (L) and E_p: every p-element of a quotient by a p'-kernel lifts to a p-element of the same order (take a Sylow p-subgroup in the preimage of its cyclic subgroup), for G and for each preimage of B. Hence no such nontrivial L exists by minimality. In fact O_{p'}(Q)=1: any normal p'-subgroup commutes with W (the commutator of the two normal subgroups lies in their trivial intersection), and C_Q(W)=W by faithfulness. Thus every normal p'-subgroup of G lies in K, giving O_{p'}(G)=1.

Let C=C_G(P). Its image centralizes W, so C≤N. The normal subgroup C∩P=Z(P) is a central Sylow p-subgroup of C since N/P is p'. By Schur–Zassenhaus C has a complement to Z(P); centrality makes C the direct product of Z(P) and that complement. The p'-factor is characteristic in C (it consists of all p'-elements), hence normal in G, and so trivial. Therefore C_G(P)=Z(P).

Finally let D be the kernel of the conjugation action G→Aut(P/Phi(P)). The kernel of Aut(P)→Aut(P/Phi(P)) is a p-group by the Burnside basis theorem. Since C_G(P)=Z(P) is a p-group, D is a normal p-subgroup of G and D≤P. Conversely inner automorphisms of P act trivially on P/Phi(P), so P≤D. This proves

    G/P ↪ GL_d(F_p),   d=dim_Fp(P/Phi(P)).

The p'-Frattini cover T→H from Section 3 must therefore act faithfully on the Frattini quotient of P, while its kernel A acts trivially on the crown quotient W. This gives concrete representation-theoretic restrictions on the remaining case.

## 5. Scope, checks and next obligation

The earlier #22 argument minimized |G| among local obstructions for fixed Q,p. Its monolithic quotient reduction applies; our argument excludes every nonabelian monolith in that reduction. It also works if the maximal p-order is fixed. The step from local obstructions back to the original conjecture remains conditional on the crown reductions; a local obstruction need not itself be a counterexample.

The normalizer lemma was cross-checked by exact permutation multiplication in S_n and A_n for n=3,4,5, with the trivial subgroup, A_n, S_n and (for n=4) V_4 when normal and contained in the ambient group; primes 2,3,5. For all eligible nested normal pairs K≤N with |N/K| a p-power, checked G=NU, G=KU, p-part of |U|, and E_p(U). Python 3.13.5: 60 eligible quadruples, 19 strict normalizer reductions, all assertions passed. These are checks of the lemma, not a counterexample enumeration; no GAP coverage.

Lean/Lake/Elan/GAP unavailable in this environment; git ls-remote failed DNS (Could not resolve host: github.com). Repository cache, unit tests and verifier **not run**. No formal declaration or checked graph edge. Independent review required. Target, Result, graph and toolchain untouched.

First unresolved obligation: exclude local obstructions with normal p-core P mapping onto W and a faithful p'-Frattini cover G/P→H, or construct one. In particular determine whether A=1 can be forced, and then exclude or realize the higher Frattini layers of P. The existing ASL2(4) relation-module membership test remains necessary for the abelian-kernel case; this note does not evaluate it.

Next commands from a configured checkout:
    python3 Lucchini/Research/p_local_normalizer_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

For formalization, start with the Sylow normalizer lemma (Sylow subgroup of N mapping onto pi(N), Frattini argument, containment of a Sylow subgroup of G), then formalize descent of the strict local inequality. No change to the final target is required.
