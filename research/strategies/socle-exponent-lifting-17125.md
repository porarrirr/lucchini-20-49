# Semisimple exponent lifting and mandatory amplification at minimal normal subgroups

Scope: #3, parent #1, graph node `target`, exploration / mathematical research.
This is an independently reviewable paper proof candidate, not a Lean theorem or a solution.
Related PRs: #8 (pullback exponent), #14 and #26 (semisimple crown kernels and cycle returns), #21 and #37 (local monolithic reductions). No selected route or graph link is asserted.

## 1. Literature and exact delta

O'Neill, Kirkby and Astra, *Conjugate pairs with the full prime spectrum in finite groups*, 25 November 2026,
[preprint](https://charlesponeill.com/maths-releases/conjugate-generation/),
[PDF](https://charlesponeill.com/maths-releases/conjugate-generation/conjugate-generation.pdf),
Theorems 7–8, Lemma 10, Proposition 17 and Section 7.

The paper controls conjugate lifts by spanning-tree labels. In 20.49 no conjugacy constraint is imposed. We can instead generate every relevant monolithic conjugation image in parallel using Gaschütz and Lucchini–Menegazzo, then preserve the **full exponent** by a faithful subdirect embedding. This includes order amplification inside a semisimple extension and does not require that the quotient action be split, coprime or free of outer automorphisms.

Only the following two classical generation results are needed:
- Gaschütz's lifting theorem: if a finite L is r-generated and a prescribed r-tuple generates L/D for D normal, it has lifts generating L.
- Lucchini–Menegazzo, *Generators for finite groups with a unique minimal normal subgroup*, Rend. Sem. Mat. Univ. Padova 98 (1997), 173–191, Theorem 1.1 (also Theorem 8 of the 17.125 preprint): a noncyclic finite L with unique minimal normal subgroup D satisfies d(L)=max(2,d(L/D)).

The claimed deduction below does not assume the new 17.125 theorem or its Lean formalization.

## 2. Exact semisimple preimage lifting

**Proposition A.** Let N be a normal subgroup of a finite G, with N a direct product of nonabelian finite simple groups (the empty product is allowed). For any prescribed pair u,v in G/N, put B=<u,v> and F=pi^(-1)(B). There exist x,y in F lifting u,v such that

    exp(<x,y>) = exp(F).

In particular, if G/N is two-generated, then G contains a two-generated subgroup with its full exponent, irrespective of the exponent amplification from N to G.

**Proof.** Work in F, and fix arbitrary x0,y0 lifting u,v. The simple factors of N are its minimal normal subgroups and are permuted by F. For each F-orbit let N_i be the product of its factors. Then N=prod_i N_i, each N_i is minimal normal in F, and different blocks commute.

Put L_i=F/C_F(N_i), with rho_i:F->L_i the conjugation map. The image D_i=rho_i(N_i) is isomorphic to N_i because N_i is centerless. It is minimal normal in L_i. The centralizer of D_i in L_i is trivial: L_i embeds in Aut(N_i), and an automorphism commuting with all inner automorphisms fixes each element of a centerless group. Every nontrivial normal subgroup of L_i intersects D_i nontrivially, since otherwise it centralizes D_i. Thus D_i is the unique minimal normal subgroup of L_i. L_i is noncyclic.

All N_j for j!=i lie in ker rho_i, so L_i/D_i is a quotient of F/N. The images of x0,y0 generate L_i/D_i. By Lucchini–Menegazzo d(L_i)=2, and by Gaschütz there are a_i,b_i generating L_i with the prescribed images in L_i/D_i. Since rho_i maps N_i onto D_i, choose n_i,m_i in N_i with

    rho_i(x0 n_i)=a_i,   rho_i(y0 m_i)=b_i.

Set x=x0 prod_i n_i and y=y0 prod_i m_i. Independence of the blocks ensures rho_i(x)=a_i and rho_i(y)=b_i simultaneously. Put H=<x,y>. H maps onto F/N and every L_i.

The joint map F -> (F/N) x prod_i L_i has kernel

    N intersect (intersect_i C_F(N_i)) = Z(N) = 1.

For an injective map into a finite product, the order of every element equals the lcm of its coordinate orders. The exponent of the group is therefore the lcm of the exponents of its coordinate images. Since H and F have the same coordinate images,

    exp(H)=lcm(exp(F/N), exp(L_1),...,exp(L_r))=exp(F).

This does NOT assert H=F: diagonal subgroups can have all coordinate images. Equality of exponents is precisely what is needed. The proof works with identity or repeated quotient generators and with B=1. QED.

## 3. Squarefree abelian normal layers

**Proposition B.** Let A be a normal abelian subgroup of finite G with squarefree exponent. For any u,v in G/A, put B=<u,v> and F=pi^(-1)(B). There exist lifts x,y with

    lcm(exp(A),exp(B)) | exp(<x,y>) | exp(F).

Proof: A is the product of its elementary abelian Sylow subgroups A_p, all normal in F. Primes of A already dividing |B| need no adjustment since exp(B) is retained. For each p dividing |A| but not |B|, work in F/(prod_{q!=p} A_q). This has normal Hall subgroup A_p and quotient B. Fix the two quotient elements. There are |A_p|^2 ordered pairs of lifts. A pair whose generated subgroup has order prime to p maps onto B and hence generates a complement to A_p. By Schur–Zassenhaus all complements are conjugate; since one complement and A_p generate the ambient group, at most |A_p| complements exist. Each complement contains exactly one lift pair. Thus not all pairs avoid p. Choose a pair retaining p for each missing prime, and combine the independent A_p adjustments. The resulting subgroup projects onto B and retains every prime of A; squarefreeness gives the divisibility. QED.

**Corollary C (mixed socle-type layer).** Suppose N=A x S is normal in G, with A central in N and abelian of squarefree exponent, and S a direct product of nonabelian simple groups. A=Z(N) and S=[N,N] are characteristic in N. For any prescribed pair in G/N generating B, in F=pi^(-1)(B) there are lifts generating H such that

    lcm(exp(A),exp(F/A)) | exp(H) | exp(F).

Apply A (the proposition) to F/A with semisimple kernel N/A to obtain a pair there preserving exp(F/A); then apply B (the proposition) to its generated subgroup's preimage in F. In particular if exp(F)=lcm(exp(A),exp(F/A)), the full preimage exponent is retained. This mixed version applies to the socle of a finite group. The quotient-pair selection problem remains if B is proper.

## 4. Global consequence for 20.49

Assume a counterexample G of least order. Every proper subgroup has strictly smaller exponent: if a proper subgroup preserved exp(G), minimality would supply a two-generated exponent-preserving subgroup of it. Every proper quotient satisfies 20.49, but it need not be exponent-minimal.

**Corollary D (mandatory amplification).** For every nontrivial minimal normal N of G,

    exp(G) > lcm(exp(N), exp(G/N)).

More generally the same holds for every nontrivial normal socle-type N as in Corollary C.

Proof: suppose equality held. Choose a two-generated B<=G/N preserving exp(G/N), using minimality of G. Its preimage F contains N and maps onto B, so exp(F) is divisible by both exp(N) and exp(G/N). Consequently exp(F)=exp(G), whence F=G by minimality and B=G/N. For nonabelian semisimple N apply Proposition A. For elementary abelian N apply Proposition B, since the lcm is exactly exp(G). For mixed N apply Corollary C: exp(F/A) is divisible by exp(S) (S injects) and exp(B); thus exp(H) is divisible by exp(N) and exp(B), giving equality. Contradiction. QED.

A stronger direct consequence of Proposition A is d(G/N)>2 for EVERY nontrivial semisimple normal N, even when exp(G) strictly exceeds the lcm above. Indeed a generating pair of G/N would lift preserving exp(G).

For elementary abelian normal N (not necessarily minimal) of characteristic p, Corollary D and the general bound exp(G) | exp(N)exp(G/N) imply

    exp(G)=p exp(G/N),   p divides exp(G/N).

This applies, for example, to a nontrivial Omega_1(Z(O_p(G))). No assertion is made that such a subgroup exists for every G.

**Corollary E (distinct exclusive amplification primes).** For every minimal normal N_i define

    Delta_i={p : v_p(exp(G)) > max(v_p(exp(N_i)),v_p(exp(G/N_i)))}.

Each Delta_i is nonempty by D. They are pairwise disjoint. Indeed distinct minimal normal subgroups intersect trivially, so G embeds in G/N_i x G/N_j, and exp(G)=lcm(exp(G/N_i),exp(G/N_j)). No prime can be lost in both quotients. Every p in Delta_i divides both |N_i| and |G/N_i|, by the product upper bound for exponents. Moreover, for p in Delta_i and a=v_p(exp(G)), every p-element x of order p^a has x^(p^(a-1)) nontrivial in N_i; their normal closure equals N_i by minimal normality. Thus two distinct elementary abelian minimal normals of the same characteristic are impossible. For N_i nonabelian these top powers generate N_i, but this does not bound its multiplicity.

## 5. Exact remaining obstruction

Do not conflate exp(B)=exp(G/N) with exp(pi^(-1)(B))=exp(G). For example G=S5 x C2, N=A5 x 1, and B the second-coordinate C2 in G/N=C2^2. Both quotient exponents are 2, but exp(pi^(-1)(B))=30 and exp(G)=60. The whole group is not a counterexample. See the separate failure record.

For a semisimple N, Proposition A shows precisely that it suffices to find a two-generated B in G/N whose **full preimage** preserves exp(G). If the quotient is two-generated, that problem is finished. If it is not, the remaining problem is selecting B to retain the maximal p-order fibers; #14 and #26 are relevant to the latter. For an abelian elementary layer, the remaining obstruction is a genuine order-amplification factor p. Neither statement implies an arbitrary minimal counterexample has a unique minimal normal subgroup or trivial soluble radical.

Next mathematical obligation: turn the exclusive amplification primes and maximal-power witnesses into a simultaneous quotient-subgroup selection criterion, in particular when the quotient is a critical abelian crown. Explore whether the known crown actions constrain the top-power normal closures enough to force a proper full-exponent preimage. Do not assume the no-amplification property; D proves the contrary for a hypothetical minimum.

## 6. Verification and handoff

`Lucchini/Research/socle_exponent_lift_check.py` tests all prescribed quotient pairs in four small finite groups (not arbitrary groups or a GAP library search):
- S5 x C2, N=A5 x 1, 16 pairs, includes the failed naive lifting criterion;
- S5 x S5, N=A5^2, 16 pairs, independent blocks;
- A5 wr C2, N=A5^2, 4 pairs, permuted simple factors;
- A4 x C5^2, A=V4 x C5^2, 9 pairs, independent missing Hall primes.

Python 3.13.5, 45 pairs, exact permutations, subgroup closures and element-order lcms, all passed. Last local run 0.93 s, peak RSS 100620 KiB (process environment measurement). Executed source Git blob 954df197a0b9606a38ea9f4f67a2b7d4f8661732.

Lean, Lake, Elan, GAP not installed in this environment. `git ls-remote https://github.com/porarrirr/lucchini-20-49 HEAD` failed with `Could not resolve host: github.com`. Repository cache, tests and verifier: **NOT RUN**. No Lean declaration claimed. Proof depends on two cited published generation results and Schur–Zassenhaus, not on unverified PR claims. Independent mathematical review (#5) needed.

First formal obligation: prove the exponent-lcm formula for an injective joint homomorphism into finite groups, then formalize the block adjustment conditional on the precise Gaschütz and Lucchini–Menegazzo statements; these literature results must not be introduced as unchecked axioms. Next run from configured Lean 4.36 checkout:

    python3 Lucchini/Research/socle_exponent_lift_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Target, Result, graph, STATUS, active route and verifier remain unchanged. Do not merge as a checked theorem or close #1/#3.
