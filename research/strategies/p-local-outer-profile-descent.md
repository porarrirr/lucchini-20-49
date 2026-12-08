# Descent through outer-coset p-order profiles

Mathematical research, refs #3 and #1; builds on draft #11's p-local monolithic reduction, but minimizes the order of the local obstruction **without fixing its p-exponent**. This is an exploration-stage paper proof candidate; no selected route, formal declaration or verified link is asserted.

## 1. Local obstruction and minimality

Fix a prime p and Q=W⋊H, W=V^t, t>=2, with V a nonzero faithful irreducible F_p H-module. Write E_p(X) for the largest order of a p-element of a finite group X (equivalently the p-part of its exponent).

A local obstruction is an epimorphism pi:G→Q such that for each proper B<Q of p-power index,

    E_p(pi^-1(B)) < E_p(G).                                      (L)

An exponent-minimal group with this crown quotient satisfies (L): its preimage over B contains a Sylow subgroup for every prime other than p, so preserving E_p would preserve the entire exponent. Q embeds in (V⋊H)^t and contains a one-coordinate V⋊H of the same exponent. Taking B to be that subgroup shows E_p(G)>E_p(Q). These arguments do not require the additional critical-crown cohomology inequalities.

Assume such an obstruction exists and choose one with |G| smallest over all (L) for this fixed Q and p, allowing E_p(G) to vary. By the reasoning in [PR #11](https://github.com/porarrirr/lucchini-20-49/pull/11) (repeated here), it has a unique minimal normal subgroup M contained in K=ker pi. Indeed, if 1≠N◁G lies in K and E_p(G/N)=E_p(G)=p^a, (L) descends to G/N, contradicting minimality. Consequently for any such N, every element x of order p^a has x^(p^(a-1)) in N. A minimal normal subgroup M' disjoint from K maps isomorphically onto an irreducible H-submodule of W: every minimal normal subgroup of Q lies in W, since C_Q(W)=W. The image has an H-stable complement W' in W by semisimplicity of W. Put L=pi^-1(W'⋊H). Then G=M'⋊L, with K∩M'=1. The quotient maps to Q and to L jointly separate points. As E_p(Q)<p^a, an element of order p^a must map to an element of that order in L, contradicting (L). Thus all minimal normal subgroups are in K; they all contain the same nonidentity top power of any chosen maximal p-element, and hence are unique.

We now give an exclusion criterion for the nonabelian case M=S^k, where S is a nonabelian finite simple group. Necessarily p divides |S| by the top-power property.

## 2. Outer profile lemma

Identify S with Inn(S). For each p-element d in Out(S) define

    c_p(d) = max { |alpha| : alpha a p-element of Aut(S), alpha S = d }.

The set is nonempty: p-elements lift to p-elements by Sylow in the preimage of their cyclic subgroup. In particular c_p(1)=E_p(S).

**Claim.** Suppose R is normal in Out(S) and for every p-element d in Out(S),

    c_p(d) = E_p(S) * |dR|.                                      (P)

Then S cannot occur in the nonabelian monolith of a smallest local obstruction. It suffices to impose (P) on the actual outer image of the stabilizer of one simple factor, with R normal in that image.

**Proof.** The centralizer C_G(M) is trivial: it is normal and meets M in Z(M)=1, and every nontrivial normal subgroup of G contains M. Thus conjugation embeds G in Aut(M)=Aut(S) wr Sym(k). The factors are permuted transitively by minimal normality. Taking labels modulo Inn(S) and then R gives a homomorphism rho:G→(Out(S)/R) wr Sym(k), and N=ker rho contains M. For the actual-stabilizer variant, identify factors by conjugations g_i taking a fixed factor to factor i. A label for g on i→j is then the action of g_j^-1 g g_i on the fixed factor, hence its outer class lies in the stabilizer image. These identifications give the same wreath multiplication.

For EVERY J≤G containing M, we have the exact formula

    E_p(J) = E_p(S) * E_p(rho(J)).                               (1)

To see the upper bound, let x be a p-element of J and consider a factor cycle of length l. The return automorphism alpha=(conj_x)^l restricted to a chosen factor has outer class d, a p-element. The cycle order in Aut(M) is l|alpha|, and its cycle order in the labelled quotient is l|dR|. Orders of the whole p-element and its image are respectively the maxima of the cycle orders (all are p-powers). Apply (P) cycle by cycle and maximize.

For the lower bound choose a p-element x in J lifting an element of order E_p(rho(J)); such a lift exists. Choose a cycle of length l with l|dR|=E_p(rho(J)). Pick a p-element alpha' in the same outer coset as the return alpha, of order c_p(d). Multiplication on the left by an element m of just the chosen factor of M adjusts the return on that factor to alpha': in (mx)^l the successive conjugates of m occupy distinct factors of that cycle, so precisely the first contributes on the chosen factor, and alpha' alpha^-1 is inner. Thus mx has action of order l c_p(d) on that cycle. Taking its p-part (raising to the prime-to-p part of its order) retains that p-power order on the cycle and stays in J. This proves the reverse inequality in (1).

If pi(N) is nontrivial, it intersects W nontrivially. Otherwise the two normal subgroups would commute, forcing pi(N)≤C_Q(W)=W and hence pi(N)=1. Set U=pi(N)∩W. Some coordinate projection f:W→V has f(U)≠0, so f(U)=V by irreducibility. Choose x with rho(x) of maximum p-power order and write pi(x)=(w,h). Choose u∈U with f(u)=-f(w) and n∈N mapping to u. Then nx belongs to J=pi^-1(ker(f)⋊H), which contains M and is proper of p-power index, but rho(nx)=rho(x). Formula (1) gives E_p(J)=E_p(G), a contradiction.

Otherwise pi(N)=1. The epimorphism pi factors through rho(G). For each B in (L), its new preimage is rho(pi^-1(B)); by (1) it loses the maximum p-power order of rho(G). Thus rho(G) is another local obstruction for the SAME Q and p, of strictly smaller order because N contains M≠1. Contradiction. Note that this descent reduces the p-exponent by E_p(S), so it cannot be justified by the fixed-exponent quotient reduction alone. QED.

Taking R=Out(S) immediately excludes all S with p not dividing |Out(S)|. A uniform coset profile is enough even when p divides the outer order. Taking R=1 handles the multiplicative profile. The two need not coincide, and the formula is not assumed for arbitrary simple groups.

## 3. All alternating simple groups

For S=A_n, n>=5, n≠6, the standard automorphism description is Aut(S)=S_n and Out(S)=C2. Odd p is covered already. For p=2 let m be the largest power of 2 at most n. The maximum order in the odd permutation coset is m, attained by an m-cycle. To attain order m in A_n requires an m-cycle (because n<2m), plus an additional even-length cycle for parity; this is possible precisely when n>=m+2. In the two exceptions n=m or m+1, order m/2 is attained by two disjoint m/2-cycles. Thus c_2(1)=m if n>=m+2 and m/2 otherwise. In the first case use R=Out(S), in the second R=1. The remaining A_6≅PSL_2(9) is covered below. All alternating simple groups are excluded.

## 4. All simple PSL_2(q)

Let q=r^f with r prime and q>=4, S=PSL_2(q). Use the standard Aut(S)=PΓL_2(q) and Out(S)=D×F, where D=C_gcd(2,q-1) is determinant square class and F=C_f is field automorphisms. The field action on D is trivial. References for these classical automorphism facts: [E.A. O'Brien, NZMRI summer school, lecture 3](https://www.math.auckland.ac.nz/~obrien/CMRDlecture3.pdf), and the discussion of PSL2 in [Almost cyclic elements in cross-characteristic representations of finite groups of Lie type](https://doi.org/10.1515/jgth-2018-0162). The exceptional alternating isomorphism PSL2(9)≅A6 is included. The following coset calculations use only the standard projective matrix model.

For a p-element d of Out(S), write m for the order of its field component; set e=E_p(S). The exact profile is:

    p=r:                c_p(d)=e*m, e=p.
    p odd, p≠r:         c_p(d)=max(e,m).
    p=2, r odd:         c_p(d)=e*(order of determinant component).

We only need p dividing |S|. Here is a proof of each row.

### Defining characteristic p=r
The determinant component of a p-element is trivial (D has order at most 2 and is trivial for even q). A p-element in S has order at most p, by the Jordan form of a 2×2 matrix, so any lift of field order m has order at most pm. Let sigma be the field automorphism in the class, of order m. On the additive unipotent subgroup u(b), b∈F_q, (u(b)sigma)^m=u(Tr_{F_q/F_{q0}} b), q0=q^(1/m). The trace is not identically zero: its polynomial is a sum of distinct powers X^(q0^i), of degree <q (the order of the summands is immaterial for a generator of the field subgroup). Choose b of nonzero trace. The lift has order pm, proving equality, including m=1. Here take R=1.

### Odd cross-characteristic p
The determinant component is again trivial. By the order formula |PSL2(q)|=q(q^2-1)/gcd(2,q-1) and the cyclic split and nonsplit tori (orders (q±1)/gcd(2,q-1)), a Sylow p-subgroup P of S is cyclic of order e. A field p-automorphism sigma of order m=p^j stabilizes some P because its cyclic p-group acts on the set of Sylow p-subgroups, whose cardinality is 1 mod p. Then P⋊<sigma> is a Sylow p-subgroup of S⋊<sigma>. All p-elements over sigma can be conjugated into it; the outer coset is preserved since the quotient is abelian. If t generates P, conjugation by sigma sends t to t^a with a≡1 mod p (a p-power automorphism of a cyclic odd p-group). Thus

    (t^i sigma)^m = t^(i*(1+a+...+a^(m-1))).

The sum has p-valuation j by the elementary lifting-the-exponent identity (also if a=1). Hence the maximum order over this coset is m*max(1,e/m)=max(e,m), attained at i=1. For m=1 the same formula holds directly. Let R be the subgroup of the cyclic field p-Sylow consisting of elements of order dividing e, viewed in D×F; it is normal and |dR|=max(1,m/e). This gives (P).

### Characteristic odd, p=2
First consider trivial field component (m=1). The maximal 2-power order in PGL2(q) is 2e, where e=2^(max(v2(q-1),v2(q+1))-1). This follows from the two cyclic tori of PGL2(q) of orders q±1; their intersections with PSL2(q) have index two, and projective unipotent elements have odd order. In particular a generator of the maximal cyclic 2-subgroup of the relevant torus is in the nonsquare determinant coset. Thus c_2 is e or 2e according to determinant class.

For m=2^j>=2, put q0=q^(1/m) and sigma the q0-Frobenius. A general generator of the same field subgroup can be replaced by sigma by raising lifts to an odd power; this bijects the p-elements in the corresponding cosets and preserves determinant and order. Now q≡1 mod 8. A Sylow 2-subgroup of PGL2(q) is <t,w>, where t is a generator of the split torus's cyclic 2-part of order 2e and w swaps the two coordinates, acting by inversion. It is sigma-stable, sigma(t)=t^q0, sigma(w)=w. The determinant square class of t is nonsquare and that of w is square since -1 is square in F_q. The group <t,w>⋊<sigma> is a Sylow 2-subgroup of PGL2(q)⋊<sigma> by the order formula. Any 2-element over sigma can be conjugated there without changing its outer class and written t^i w^epsilon sigma, epsilon=0 or 1, with determinant component i mod 2. Raising to m gives t^(i N), with

    a=(-1)^epsilon q0,   N=1+a+...+a^(m-1),
    v2(N)=v2(a+1)+j-1 >= j.

The last equality follows from the even-exponent lifting-the-exponent identity. Choose epsilon so a≡1 mod 4 to attain j. Also v2(q-1)=v2(q0-1)+v2(q0+1)+j-1>=j+2, so e>=2m. The order of the element is m times the order of t^(i N), at most e for even i and 2e for odd i, with equality at i=2 or i=1 respectively using the chosen epsilon. Therefore c_2 depends only on determinant, not field order. Take R=F, so |dR| is 1 or 2 as required.

These three cases prove the profile identity (P) for every simple PSL2(q), including A5 and A6, for every relevant p. Applying Section 2 excludes such a monolith in a smallest local obstruction.

## 5. Computational cross-check and remaining obligations

Exact Python 3.13.5 enumeration with no external dependencies: [outer_profile_check.py](../../Lucchini/Research/outer_profile_check.py), command

    python3 Lucchini/Research/outer_profile_check.py

The script enumerates projective matrices normalized by their first nonzero entry, acts on the projective line with every field automorphism, computes exact cycle orders, and checks the three formulae for all p dividing |PSL2(q)| and all outer p-cosets. Coverage:

    q=4: 120 elements; 4 prime/coset checks passed
    q=5: 120 elements; 4 prime/coset checks passed
    q=7: 336 elements; 4 prime/coset checks passed
    q=8: 1512 elements; 5 prime/coset checks passed
    q=9: 1440 elements; 6 prime/coset checks passed
    q=11: 1320 elements; 5 prime/coset checks passed
    q=13: 2184 elements; 5 prime/coset checks passed
    q=16: 16320 elements; 7 prime/coset checks passed
    q=25: 31200 elements; 7 prime/coset checks passed
    q=27: 58968 elements; 7 prime/coset checks passed
    total: 113520 elements; 54 prime/coset checks

This tests the profile formula only, not the arbitrary-group descent. It also checks that ignoring the determinant component fails, e.g. PSL2(7) has maximum 2-order 4 and the nontrivial outer coset has maximum 8; requiring proportionality to the full outer order fails e.g. the field involution coset of PSL2(9), where maximum order remains 4. The intermediate quotient R is essential to the approach.

Remaining goals: prove (P) for more simple groups or replace it by a weaker sufficient criterion; if (P) fails, analyze the actual stabilizer outer image and the image of the kernel of the corresponding labelled action in Q. The abelian monolith case is not excluded. In particular this does not prove that the original exponent-minimal group has an abelian monolith: the minimization is among local obstructions for fixed Q and p, not among full counterexamples, and the p-exponent can shrink. To resolve the conjecture via this route one must exclude all local obstructions for every critical crown, or otherwise dispose of the remaining groups. No final theorem or counterexample asserted.

Verification: exact script executed as above. Lean/Lake/Elan/GAP unavailable locally; git ls-remote failed DNS. The paper proof and general profile are independent-review candidates and are not Lean verified. python3 scripts/verify.py not run; open a draft for independent review per current AGENTS.md. From a checkout, run the Python command above, lake exe cache get, python3 -m unittest discover -s tests, and python3 scripts/verify.py. No changes to Target, Result, verifier, active route or proof graph (exploratory prose only).
