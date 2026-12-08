# Abelian crown quotient: exponent deficit and a cocycle-evaluation obstruction

Issue: #3 (parent #1; graph node `target`). Role: mathematical research, exploration. Status: paper proof / necessary conditions, not Lean-verified; no active route or final theorem claimed.

## Setup and literature

Write e(X) for the exponent of a finite group X and d(X) for its minimum number of generators. Call G exponent-minimal when every proper subgroup has strictly smaller exponent. Every finite group has an exponent-minimal subgroup with the same exponent, by choosing one of minimum order. Consequently 20.49 is equivalent to d(G) <= 2 for every exponent-minimal finite G.

Reference: Detomi, Lucchini and Roney-Dougal, *Coprime invariable generation and minimal-exponent groups*, J. Pure Appl. Algebra 219 (2015), arXiv:1410.7569 (https://arxiv.org/abs/1410.7569). Numbering below refers to arXiv v1. The introduction proves that exponent-minimal groups are coprimely invariably generated (CIG): choose one element of maximum prime-power order for each prime; arbitrary independent conjugates still generate a subgroup of full exponent and hence the entire group. CIG passes to quotients. Theorems 1.2 and 1.3 give d(G) <= 3, and <= 2 in the soluble case. Section 2 gives the crown quotient reduction; its proof of Theorem 1.2, section 5, eliminates the nonabelian-socle case of a generator-critical crown quotient. We use these published results, not a new proof of them.

Suppose G is exponent-minimal and d(G)=3. Choose a crown-based quotient Q of G, minimally 3-generated among quotients, with Q=L_t, where L is primitive monolithic, and d(Q)=3>d(L/soc(L)). By the cited nonabelian-socle argument, the socle V of L is abelian, and L=V semidirect H, with V a faithful irreducible F_p H-module. Then Q=V^t semidirect H with diagonal H-action. Let pi:G -> Q be the epimorphism and K=ker(pi). Write D=End_H(V) (a finite field by Schur and Wedderburn), r=dim_D V, s=dim_D H^1(H,V). Theorem 2.1, Theorem 2.2 and Theorem 4.1 give

    d(H)<=2, 0<s<r, 2<=t<=r, t+s>r.

Indeed the trivial H-action case has V=C_p, r=1, s=0, t<=1, and cannot give d(Q)=3. In the nontrivial case d(Q)=max(d(H),1+ceil((t+s)/r)). In particular H is not p-soluble by the cohomology vanishing theorem 2.3.

## Lemma 1 (strict p-exponent deficit)

More generally assume G is exponent-minimal and has an epimorphism onto Q=V^t semidirect H with V a nonzero elementary abelian p-group, diagonal action and t>=2. No irreducibility assumption is needed for this lemma. Then

    v_p(e(G)) > v_p(e(Q)).

Proof. The coordinate maps exhibit Q as a subgroup of L^t, where L=V semidirect H, and the first coordinate map is surjective. Thus e(Q)=e(L). Let B=V x 0 x ... x 0 semidirect H, a proper subgroup of Q isomorphic to L. Let M=pi^{-1}(B), proper in G.

For every prime q != p dividing e(G), choose a q-element y of order q^{v_q(e(G))}. Its image is a q-element (possibly identity) of Q. Every q-element of Q is conjugate into H: in the preimage of its cyclic image in H, the normal subgroup V^t is a Hall p-subgroup and Schur-Zassenhaus conjugates the cyclic q-subgroup into the corresponding complement. Hence some conjugate of y in G belongs to M, so v_q(e(M))=v_q(e(G)).

If the p-parts of e(G) and e(Q) were equal, B would contain a p-element of that full p-power order. Lift it to M and take the p-part of the lift (a suitable power), which still maps to an element of that order. Its order must equal that full p-power because M<=G. Hence e(M)=e(G), contradicting exponent-minimality. This proves the strict inequality. In particular p divides |K|, and K is nontrivial.

This also pinpoints why merely lifting an exponent-full subgroup of Q is insufficient: the missing p-power must be supplied in the kernel.

## Lemma 2 (every maximal p-power witness avoids cocycle evaluations)

Assume now V is irreducible as in the setup. Let x be ANY p-element of G of order p^a, a=v_p(e(G)), and write pi(x)=(v,h) with v=(v_1,...,v_t). For h in H let

    E_h={delta(h): delta in Z^1(H,V)} <=_D V,

where delta(uv)=delta(u)+u delta(v) for the left action. Then the classes v_i+E_h are D-linearly independent in V/E_h. Consequently

    t <= r-dim_D E_h,
    rank_D(h-1) <= dim_D E_h <= r-t < s

for a generator-critical quotient in the setup.

Proof. Suppose a nonzero tuple c=(c_1,...,c_t) in D^t satisfies sum c_i v_i=delta(h) for some 1-cocycle delta. Define f:V^t->V by f(w)=sum c_i w_i. This is an H-module epimorphism since a nonzero coefficient is invertible. Thus F:Q->L, (w,k)->(f(w),k), is an epimorphism. The graph C_delta={(delta(k),k): k in H} is a complement to V in L. It is a proper subgroup because V is nonzero. The subgroup M=(F pi)^{-1}(C_delta) is proper in G and contains x by assumption. For each prime q != p choose a maximal q-power witness y in G. Its image under F pi is conjugate into C_delta, by Schur-Zassenhaus applied to the cyclic image in H and the elementary abelian normal subgroup V. Lift a suitable conjugating element along F pi; a conjugate of y belongs to M. Thus M contains witnesses for every maximal prime-power in e(G), and e(M)=e(G), contradiction. This proves independence. The dimension bound follows. Every coboundary delta_z(k)=kz-z is a cocycle, so (h-1)V is contained in E_h. Finally t+s>r gives r-t<s.

In particular if s=1 then h acts trivially on V and faithfulness forces h=1. Independence forces v nonzero, so pi(x) has order p. Therefore x^p belongs to K and has order p^{a-1}. In this case every maximal p-power witness lies over V^t and K has p-exponent at least p^{a-1} (a>=2 by Lemma 1).

## Exact remaining obligation

To prove 20.49 by this route, exclude every exponent-minimal G admitting the generator-critical abelian crown quotient above, with the strict p-exponent loss and cocycle-evaluation restrictions for all maximal p-power witnesses. The results here do not exclude such an extension. The mere fact that Q has d(Q)=3 does not refute 20.49: Proposition 3.1 of the cited paper gives a 3-generated CIG crown power with a proper exponent-full diagonal subgroup. Nor is exponent-minimality inherited by quotients. We make no claim that the new necessary conditions are sufficient or absent from all prior literature.

## Verification / handoff

No change to Target.lean, Result.lean, the toolchain, or the proof graph. The proofs above are mathematical text, not kernel-checked declarations. No Lean/Lake executable is available in the current execution environment; cloning main via git was blocked by DNS. Thus scripts/verify.py could not be run, and no PR is opened before this required check. Next commands from a real checkout of this branch:

    lake exe cache get
    python3 scripts/verify.py

First unresolved mathematical goal: eliminate the extension K -> G -> Q under the necessary conditions above (or construct an exponent-minimal example). Obtain independent mathematical review in #5 before promoting a route.
