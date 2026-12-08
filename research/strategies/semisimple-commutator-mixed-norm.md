# Mixed fourth powers, semisimple commutator modules, and the crown base

Refs #3, #1, #54, #64, #69, #70, #71. Mathematical research, exploration; graph node target, no selected route. The central-commutator subcase overlaps independently submitted #69. The new result here is the semisimple (possibly nontrivial and higher-dimensional) commutator-module case, and the module-radical obstruction without semisimplicity. No global lattice calculation is assumed except in the explicitly conditional last corollary.

## Statement

Let D be any finite field of characteristic two, W=M_2(D) additively, H=SL_2(D) acting by left multiplication, and Q=W semidirect H. Let G -> Q be an epimorphism with finite class-at-most-two kernel K of exponent dividing four. Call a 2-element of Q BAD if it is not a full-rank base element. Assume every lift of every BAD element has fourth power 1. Set Z=Z(K), C=[K,K], V=K/Z. These are respectively an abelian group, an elementary abelian 2-group, and an elementary abelian 2-group; all are Q-modules under conjugation. Write J for the augmentation ideal of F2[W].

1. If C is semisimple as an F2[Q]-module, then J^2 V=0. If G centralizes C, in fact JV=0 (also independently obtained in #69).
2. Under the semisimple hypothesis, the fourth power of a lift of any w in W is independent of the lift. Thus no selective order-eight extension in this class can split over W, or even contain a subgroup of exponent dividing four that surjects onto W.
3. Without any semisimplicity hypothesis, for two lifts x and kx of w in W, the difference (kx)^4 x^(-4) belongs to rad_Q(C), the intersection of all maximal Q-submodules of C (rad_Q(0)=0). In particular, if the extension splits over W, every potential good fourth power lies in rad_Q(C), so a nonzero witness requires a nonsemisimple commutator module.

This addresses the a=3 branch of #54/#71, not a=4, higher class, or other crown types. It does not assert the target is solved.

## Mixed identity

Since K has class at most two, (ab)^4=a^4 b^4 [b,a]^6 and [a^4,b]=[a,b]^4. Thus each commutator has order dividing two; squares are central. The commutator pairing b:V x V -> C is alternating, F2-bilinear, Q-equivariant, and has zero radical. Write C and V additively.

If C is semisimple, W acts trivially on C. Indeed for any nonzero simple constituent the normal 2-group W has a nonzero fixed vector (orbit counting on the additive group); its fixed space is Q-invariant, hence the whole constituent. This argument does not assume H is semisimple in characteristic two.

More generally assume for this paragraph only that W centralizes C. For q=(w,h) with h a nonidentity involution in H, take a lift y. Such q is BAD, has order dividing four, and y^4=1. Put alpha=conjugation by y on K, S=q acting on V, T=q acting on C. Since q^2 is in W, T^2=1, while S^4=1. The norm word F(k)=product_{i=0}^3 alpha^i(k) equals (ky)^4 and is identically 1. Collection as in #54 shows that for all u,v in V its mixed defect is

    0 = sum_{0<=i<j<4} b(S^i v,S^j u)
      = (1+T+T^2)b(v,Su) + (1+T)b(v,S^2u) + b(v,S^3u).

Here the coefficients are endomorphisms of C, not scalars unless C is central. Replace u by S^(-1)u and use T^2=1 to obtain

    b(v,(1+S^2)u) = (1+T)b(v,(1+S)u).                 (1)

In the special case T=1, zero radical gives S^2=1. The more general right-hand side of (1) is essential.

## Control of the W augmentation action

For a D-line L in D^2, put W_L={matrices with both columns in L}. Let U_L be the subgroup of H fixing L pointwise. Every nonidentity h in U_L has order two and image(h-1)=kernel(h-1)=L, and U_L is the full additive unipotent root group. Thus for every s in W_L and every such h choose w with (1+h)w=s. Then q=(w,h) is BAD and q^2=(s,1). Write N_s=1+s on V. Equation (1) gives

    b(V,N_s V) is contained in E_L
    E_L = intersection_{1!=h in U_L} im(1+h on C).    (2)

The containment E_L <= C^{U_L} follows from (1+h)^2=0 for each nonidentity h. For distinct lines L,L', U_L and U_L' generate H: conjugate the two lines to the coordinate lines and use the upper and lower elementary matrices, which generate SL2(D). For semisimple C, E_L intersect E_L'=0: on a trivial simple summand each image is zero, while on a nontrivial simple summand the intersection is fixed by H and hence zero. W acts trivially, so simplicity as Q-module here is equivalent to simplicity as H-module.

If s in W_L and t in W_L' with L!=L', commutativity of W and (2) give b(V,N_s N_t V) contained in both E_L and E_L'. Zero radical gives N_s N_t=0 on V.

For the same-line case no semisimplicity is needed. Since F(k)=1 for all lifts of BAD q, projecting to V gives the linear relation (1+q+q^2+q^3)V=0. If s,t in W_L, take q=(w,h) as above with q^2=s; q'=tq also has square s and is BAD because its H component is h. Subtract their two norm operators over F2:

    (1+q+q^2+q^3)+(1+q'+q'^2+q'^3)
      = (1+s)(1+t)q.

Consequently N_s N_t=0. The case s=0 is automatic. Rank-one translations (the union of the W_L) generate W, for example by decomposing a matrix into its two columns. Since all pairwise augmentation products of these generators vanish, N_{s+t}=N_s+N_t+N_sN_t gives J^2V=0 and N_{s+t}=N_s+N_t for arbitrary s,t in W. If C is centralized by G, all E_L=0 and (2) directly gives JV=0.

## Lift independence

Continue with C semisimple. Let x lift any w in W, k in K, alpha=conjugation by x, and z=x^2 in K. Since w is an involution or identity, alpha(z)=z. Collection gives

    (kx)^4 = (k alpha(k) z)^2
    (kx)^4 x^(-4) = k^2 alpha(k^2) [alpha(k),k] [z,k alpha(k)].

All the displayed factors after cancellation of z^2 are central in K. The last commutator is 1: [z,alpha(k)]=alpha([z,k])=[z,k], because W centralizes C, and commutators have order at most two. Hence the lift difference is

    f_w(k) = k^2 w(k^2) b(kZ,w(kZ)),                   (3)

using multiplicative notation for the central product, with b interpreted as a central group element. The actions on squares and on V factor through Q; in particular (3) is independent of the initial lift.

For every rank-one s, the hypothesis says all lifts have fourth power one. Thus (3) gives k^2 s(k^2)=b(kZ,s(kZ)). Write w=s_1+...+s_l as a sum of rank-one elements. Telescope k^2 w(k^2) into the product of k^2 s_i(k^2), translated by the preceding s_j. Each of these differences is in C, which W centralizes, so the translates do not change them. On V, J^2V=0 gives w=1+sum_i N_{s_i}. Alternation and bilinearity give b(kZ,w(kZ))=sum_i b(kZ,s_i(kZ)). The two factors in (3) therefore cancel. This proves lift independence. If a subgroup of exponent at most four surjects onto W, choose a lift in it and obtain x^4=1 for every lift; this includes a splitting of the extension over W.

In particular this applies even if the extension over H does not split. If a good order-eight lift exists in the semisimple case, every lift of that same good element has order eight, rather than merely some lift.

## Radical obstruction and central special cases

For arbitrary C, first quotient by C. Its kernel A=K/C is abelian, of exponent dividing four. For any rank-one s and lift y the difference of (ky)^4 and y^4 in A is 2(1+s)k. It vanishes; rank-one translations generate W, so W fixes 2A. Thus for all w the lift difference is in C, without assuming semisimplicity. For each maximal Q-submodule N of C the quotient G/N has class-two exponent-four kernel K/N, with commutator subgroup C/N simple. The BAD power condition is inherited (every lift comes from one upstairs), and the semisimple result proves the difference is in N. Intersect over N to obtain rad_Q(C). If the extension splits over W, compare any lift with an involutory lift; its fourth power belongs to this radical. This proof does not assume a simple quotient detects a specified nonzero vector: that would be false for a vector in the radical.

For central C, JV=0 by (2). If in addition Z has exponent two and W centralizes Z, then any lift x of w in W induces a central automorphism alpha on K fixing Z pointwise. For k in K write alpha(k)=k d with d in Z. Then alpha^2(k)=k d^2=k. Since alpha^2 is conjugation by x^2, we obtain x^2 in Z and x^4=1. This excludes extraspecial kernels, and special kernels with elementary abelian center centralized by G, even without splitting over W. The cyclic-center case is treated more generally in concurrent #69, so this overlap is not claimed as a distinct exclusion.

One further conditional constraint for noncyclic centers: if C has order two and G centralizes C, put N=Z^2[Z,pi^(-1)(W)], normal in G. For x above W, JV=0 implies alpha(k)=kd with d in Z, so [x^2,k]=d alpha(d) belongs to N intersect C. If a good x has x^4 nontrivial in C, then either x^2 in Z, giving x^4 in Z^2, or some commutator [x^2,k] is the unique nontrivial element of C, hence equals x^4 and lies in N. Thus x^4 in N in either case. The hypothesis x^4 in C follows from the fixed-Q global abelian exclusions #36/#48/#66, conditional on independent review of those candidates. No assertion is made that N is trivial for an arbitrary center.

## Reproduction and limits

Run python3 Lucchini/Research/crown_mixed_norm_check.py. Python 3.13.5 exact checks in central products of D8, in D8 x D8 with an order-four swap-twist automorphism, and in a split C2 extension of a central product (including 16 actual order-eight lifts): 267,264 ordered kernel-pair checks of collection and (1), plus 1,024 lift-variation checks. The crown computation independently verifies all ten distinct-line generation tests, 3,840 norm-difference identities (including degenerate cases), and the rank-one decomposition property. The group examples deliberately include nonzero mixed defects: testing a single forbidden lift is not enough. They are not full-crown extensions or counterexamples to 20.49. No GAP library coverage is claimed.

First remaining mathematical obligations: for a=3, the nonsplit-over-W class with nonzero good fourth power even after factoring out the commutator module radical; and for split-over-W, the radical case itself. In the #54 finite pair algorithm, one can impose J^2V=0 in any semisimple commutator quotient, but not in the full universal quotient without justification. The exponent-eight kernel test in #71 and other crowns are unaffected. Formalizer: first prove the mixed identity (1) with T^2=1, then the same-line norm identity and radical containment. No Lean theorem or formal/linked graph change claimed.

Lean/Lake/Elan/GAP unavailable, git ls-remote failed DNS (Could not resolve host: github.com). Repository cache, Python unittest suite, and verifier **not run**; independent mathematical review (#5) required. Next commands: python3 Lucchini/Research/crown_mixed_norm_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target, Result, active route, proof graph and verifier unchanged. Do not close #1 or #3.
