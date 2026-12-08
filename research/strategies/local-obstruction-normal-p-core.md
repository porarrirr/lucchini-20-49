# Reduction of every crown-local obstruction to a group of characteristic p

Mathematical research, exploration; refs #3, #1, graph node `target`. Builds on the p-local monolithic reductions in #11/#21/#22, and removes their nonabelian-monolith branch for a *minimal local obstruction*, even at a fixed maximal p-order. It uses the Sylow normalizer idea of #20 §4, but needs neither its Frattini-action hypothesis nor preservation of the full exponent. Paper proof candidate, not a verified Lean theorem.

## 1. Sylow normalizer reduction for arbitrary kernels

Let pi:G -> Q be an epimorphism of finite groups with kernel K. Let W be any normal p-subgroup of Q, and U=pi^(-1)(W). For any Sylow p-subgroup S of G set P=S intersect U and N=N_G(P). Write E_p(X) for the p-part of exp(X), equivalently the largest order of a p-element.

Claim:
- P is Sylow in U and pi(P)=W;
- S <= N, G=K N, and E_p(N)=E_p(G);
- P is a normal Sylow p-subgroup of N intersect U, and P intersect K is a normal Sylow p-subgroup of N intersect K.

Proof. Since U is normal in G, S intersect U is Sylow in U and normal in S. Its image is a Sylow subgroup of the p-group U/K=W, hence is W. In particular U=KP. Frattini's argument gives G=U N_G(P)=K P N=K N. Also S<=N because P is normal in S. This gives equality of p-exponents, since a Sylow p-subgroup realizes the p-part of the group exponent. Finally P is normal in N by definition and lies in N intersect U, where it is still Sylow. Intersect with the normal subgroup N intersect K to get the last assertion. QED.

There is no assumption that K is soluble, nilpotent, a p-group, or that any maximal p-witness lies over W. The use of S intersect U rather than an arbitrary Sylow subgroup of U ensures that N contains an entire Sylow subgroup of G.

## 2. Consequence for the local obstruction (fixed p-exponent)

Now take Q=W semidirect H, W=V^t, t>=2, V a nonzero faithful irreducible F_p H-module. Suppose

    (L) E_p(pi^(-1)(B)) < E_p(G)
        for every proper B<Q of p-power index.

The same proof works for the formulation restricted to proper B containing H, as used by #21. This hypothesis holds for an exponent-minimal G over such a crown quotient (in the p-power-index formulation, each preimage contains a Sylow subgroup for every prime other than p). The p-exponent p^a of G exceeds E_p(Q): a one-coordinate crown B has the same exponent as Q because Q embeds in the direct product of t copies of B and contains B. Sylow lifting in pi^(-1)(B) would contradict (L) if E_p(G)=E_p(Q).

The restriction pi|N is onto by Section 1. For every B in (L) its preimage in N is contained in its preimage in G, so (L) is preserved, with the SAME p^a. Thus among all local obstructions for this fixed Q, p and p^a choose one of least order. Applying Section 1 forces G=N. Hence P is normal in G, pi(P)=W, P is Sylow in U, and U/P is a p'-group.

In fact P=O_p(G): O_p(Q)=W because the normal p-subgroup O_p(H) fixes a nonzero subspace of V, which is H-invariant and thus all of V, so faithfulness gives O_p(H)=1. Consequently every normal p-subgroup of G is contained in U and then in its unique Sylow subgroup P.

**This eliminates every nonabelian monolith in the reduced problem.** For completeness, the monolith proof is recalled here. Every nontrivial normal L<=K must destroy the maximal p-order on quotienting, since otherwise G/L is a smaller local obstruction with the same p^a; the preimages of B in that quotient are images of the old preimages. Therefore every such L contains x^(p^(a-1)) for every maximal p-element x.

If a minimal normal subgroup M is not contained in K, then M intersect K=1. Its image is a minimal normal subgroup of Q, necessarily in W: a normal subgroup disjoint from W centralizes W, whereas C_Q(W)=W. The image is a simple submodule of the semisimple H-module W and has an H-invariant complement W0 there. Set B=W0 semidirect H. Its preimage L0 satisfies G=M L0, so L0 surjects onto G/M. It follows from (L) that E_p(G/M)<p^a. Thus every maximal p-element x has x^(p^(a-1)) in M; that nonidentity element is also in K since E_p(Q)<p^a, contradicting M intersect K=1.

All minimal normal subgroups are therefore in K; they contain the same nonidentity top power, so there is just one, M. Since P is a nontrivial normal p-subgroup, it contains M. The normal p-subgroup M is elementary abelian (its center and subgroup of elements of order dividing p are characteristic), and M<=Z(P), since the fixed points of the p-group P on M are nonzero and G-invariant. In particular the entire nonabelian monolith case, including all simple types not handled by #22, can be bypassed. This does NOT show that every nonminimal local obstruction has an abelian monolith, nor that an exponent-minimal original group itself has normal P; the reduction preserves only the p-part of the exponent.

## 3. Characteristic p and a faithful linear quotient

For the least-order local obstruction above put T=G/P, J=U/P, and R=K intersect P. We have

    P=O_p(G),   O_p(T)=1,
    J normal in T, |J| coprime to p, T/J isomorphic to H,
    K/R isomorphic to J.

Also O_{p'}(G)=1: any normal p'-subgroup A has image normal in Q, disjoint from W and hence centralizing W, so A<=K; quotienting A preserves the maximal p-order, which is incompatible with minimality if A is nontrivial.

Claim C_G(P)=Z(P). Its image in Q centralizes W, hence C=C_G(P)<=U. Its intersection with P is Z(P), a central Sylow p-subgroup of C because U/P is a p'-group. Schur–Zassenhaus gives a p'-complement D in C; the product is direct since Z(P) is central, and D is characteristic in C (it is the set of p'-elements). Thus D is normal in G, forcing D=1. This proves the claim, i.e. G is of characteristic p.

Let A=P/Phi(P) with Phi the Frattini subgroup. Then T embeds faithfully in GL(A) by conjugation: P acts trivially on A and the kernel in Aut(P) of the action on A is a p-group by the Burnside basis theorem. Since C_G(P)<=P, the kernel of T's action on A is a normal p-subgroup of T, which must be trivial. As W is elementary abelian, P->W induces a surjective T-equivariant linear map A->W, with J acting trivially on W. By coprime averaging for J,

    A=A^J direct_sum [A,J],   [A,J]<=ker(A->W).

Both summands are T-invariant since J is normal. J acts faithfully on the second summand because it acts trivially on the first and T acts faithfully on A. If e=dim_Fp A-dim_Fp W, then J embeds in GL_e(p): its faithful summand has dimension <=e and can be extended by a trivial summand. In particular
- if e=0, J=1 and the original crown kernel K is a p-group;
- if p=2 and e<=1, J=1;
- otherwise the extra generator directions of P (beyond W) must accommodate a faithful coprime representation of J.

This makes the residual obstruction precise. It is not valid to silently set J=1 just because P is normal or G is of characteristic p.

A further constraint when J!=1: let D be a Hall p'-complement of R in K (R is the normal Sylow p-subgroup of K). Schur–Zassenhaus conjugacy implies G=R N_G(D) (the normalizer of D in G). Hence N_G(D) still surjects onto Q. If it contained a maximal p-element, it would be a local obstruction with the same p^a; minimality would imply D normal in G and hence trivial. Therefore E_p(N_G(D))<p^a for every such complement. In particular no maximal p-element in P centralizes D. This identifies the exact obstacle to the tempting second normalizer reduction.

## 4. Verification and handoff

The proof uses Sylow's theorem, the Frattini argument (Mathlib.GroupTheory.Sylow, `Sylow.normalizer_sup_eq_top`), the Burnside basis theorem (kernel of Aut(P)->Aut(P/Phi(P)) a p-group), Schur–Zassenhaus, and elementary semisimplicity of the given W. The main new step, Section 1, needs only Sylow theory and Frattini's argument. See https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Sylow.html for the mathlib entry point; the exact pinned API still needs checking.

Exact Python 3.13.5 checks (`python3 Lucchini/Research/normal_p_core_check.py`), no external libraries:
- S3 x D8, p=2, |G|=48, |U|=12, |P|=4, |N|=16, |N intersect K|=1. A maximal order-4 witness lies outside U.
- A4, p=3, |G|=12, |U|=12, |P|=3, |N|=3, |N intersect K|=1.
- C2^2 x A4, p=2, |G|=48, |U|=48, |P|=16, |N|=48, |N intersect K|=12. It demonstrates that a normal P and C_G(P)=Z(P) do not by themselves force K to be a p-group. It is not a minimal local obstruction.

All exact assertions passed. These are sanity checks of the reduction, not a GAP library search or verification of the general theorem. Lean, Lake, Elan and GAP unavailable in this environment; git ls-remote fails DNS. Repository cache, tests and verifier not run. No formal declaration or linked graph edge claimed. Target, Result, selected route, proof graph, toolchain and verifier unchanged.

First remaining mathematical obligation: rule out local obstructions with P=O_p(G) surjecting onto W, unique elementary abelian monolith M<=Z(P) intersect K, and T a faithful group on P/Phi(P) with normal p'-kernel J over H. Either eliminate J using the no-maximal-witness-in-N_G(D) condition, or handle the residual p-core extension with J=1 (including the concrete relation-module tests #18–#20). The reduction does not solve the conjecture. Next: `python3 Lucchini/Research/normal_p_core_check.py && lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py`. Independent mathematical review in #5, then formalize the Sylow normalizer and minimality steps. The verifier does not certify the prose proof.
