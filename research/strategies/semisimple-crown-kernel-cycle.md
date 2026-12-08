# Exclusion of direct products of nonabelian simple groups as critical crown kernels

Mathematical research, refs #3, #1, and draft #9. Paper proof candidate, not Lean-verified. No route selection. Uses the critical abelian crown reduction in [the witness-rank note](https://github.com/porarrirr/lucchini-20-49/blob/2863e27be33b91227049643447468d09e65976fe/research/strategies/abelian-crown-exponent-deficit.md) and complements the centerless outer-action obstruction in #9.

## Statement

Suppose G is finite exponent-minimal (every proper subgroup has strictly smaller exponent), pi:G -> Q=W semidirect H is onto, W=V^t, V a faithful irreducible F_p H-module, D=End_H(V), r=dim_D V, s=dim_D H^1(H,V), and 2<=t<=r<t+s. Then K=ker(pi) cannot be a direct product of nonabelian finite simple groups (allowing distinct isomorphism types and arbitrary multiplicities).

More generally the proof only needs the p-local condition that every proper subgroup of G of p-power index loses the p-part of exp(G). The conclusion applies to G/N for N normal in G contained in K if K/N is such a direct product and the p-part of exp(G/N) is unchanged. In particular if K has a normal p'-subgroup N normal in G with semisimple K/N, this configuration is impossible.

## 1. Local exponent test

Put p^a=exp_p(G). The inverse image of a proper subgroup of Q of p-power index retains every other prime part of the exponent (by Sylow), so has p-exponent at most p^(a-1). A single-coordinate crown with H has the exponent of Q, since Q embeds in (V semidirect H)^t. Its preimage is proper of p-power index, hence exp_p(Q)<p^a.

If w=(v_i) in W is D-linearly dependent, choose a nonzero coordinate linear combination f:W->V with f(w)=0. The subgroup ker(f) semidirect H is proper of p-power index and contains (w,h) for every h. Therefore NO p-element of order p^a can project to (w,h) with D-dependent coordinates. This uses only the local exponent condition.

Take x a p-element of order p^a, q=pi(x)=(w,h), n=|q|, so n<p^a. Let K be a direct product of nonabelian simple groups. Conjugation on K by x^n is inner, with order |x^n|=p^a/n because Z(K)=1. Choose an isotypic block B=S^m where some component of x^n has that order. Each such block is characteristic in K. The restriction of conjugation by x to B has order p^a: its n-th power has order p^a/n, and its order divides p^a.

Let rho:Q->Sym(m) be the permutation of these simple factors (inner automorphisms preserve each factor). Let theta:Q->Out(B) be the induced outer action. The following two cases exhaust the possibilities.

## 2. Case rho(W) is nontrivial

Set U=ker(rho) intersect W. This is a proper H-submodule of the semisimple isotypic W, so W/U is a nonzero direct sum of copies of V and H acts faithfully on it. For any (u,k) in ker(rho), its conjugation on W/U is trivial, hence k=1. Therefore ker(rho)=U and rho identifies Q/U with its permutation image.

We construct q'=(w',h), supported on at most one coordinate of W, such that rho(q') has order n. Set b=|h|. Since W is elementary abelian, n is b or pb. If n=b, take w'=0. Otherwise N_b=1+h+...+h^(b-1) is a nonzero operator on V, since q^b=(N_b w,1) is nonzero. The same operator on W/U is nonzero since W/U is a nonzero direct sum of copies of V. As individual coordinates span W, there is w' supported in one coordinate with N_b w' not in U. Then rho(q') has order pb=n. This also includes h=1.

A permutation of p-power order n has a cycle of length n. Choose any lift y of q'. Its action around this cycle returns to a chosen factor S by an inner automorphism, since y^n is in K. By multiplying y on the left by an element of that single factor we can prescribe its return inner automorphism arbitrarily: in (ky)^n the product of the n successive conjugates of k has exactly one factor at the chosen location. Choose the return automorphism to be conjugation by a p-element of S of maximal order exp_p(S). On the cycle the modified action has order n exp_p(S), at least p^a because x^n has a component in S of order p^a/n.

Take the p-part of the modified lift (a power whose exponent is prime to p). Its action on this cycle still has order n exp_p(S), so its order is at least p^a, hence equals p^a by definition. It belongs to the preimage of the single-coordinate crown (or H), a proper subgroup of p-power index. Contradiction. No hypothesis about the outer labels on individual edges of the cycle is needed.

## 3. Case rho(W)=1: a linear rank obstruction

All W-elements fix every factor of B. The permutation of q equals that of (0,h). Choose a cycle C of length l on which the action of x has order p^a; this exists because the order of a permutation-with-labels automorphism is the lcm of its restrictions to the disjoint cycles. Fix a factor i on C. The return automorphism alpha=(conj_x)^l restricted to i has order p^a/l. Indeed a cycle of length l with return automorphism alpha has order l|alpha|; returns at different locations are conjugate by the transport isomorphisms.

Let lambda_i:W->Out(S) be the i-th component of theta restricted to W. It is a homomorphism, and its image is elementary abelian of rank k. The return outer class of q at i is
    lambda_i(N_l w) * theta_i((0,h^l)),
where N_l=1+h+...+h^(l-1) and theta_i is the restriction of the outer action of the factor stabilizer to that factor. The second term is defined because h^l fixes i. Consequently we need only find a D-dependent w' with
    L(w')=L(w),    L=lambda_i composed with N_l.
The map L is F_p-linear into an elementary abelian p-group of rank at most k; it need not be D-linear.

### Linear lemma A
If L:V^t -> E is F_p-linear and dim_Fp(im L)<=t with t>=2, then every value in im L is attained on a D-dependent tuple.

Proof: write L=sum L_j on coordinates. If some coordinate image has dimension >=2, start with it and add coordinate images that increase the span until they span im L; at most t-1 coordinates suffice. Otherwise all coordinate images have dimension <=1. If a proper subset spans, use it. In the remaining case there are exactly t independent one-dimensional coordinate images. Pick two coordinates. Their nonzero linear maps have proper kernels in V, and two proper vector subspaces cannot cover V. Choose a vector v outside both kernels. By scaling v independently by elements of F_p, realize the two prescribed coordinate values using vectors in Dv. Realize other coordinates independently. The first two vectors are D-dependent (also when either value is zero).

### Linear lemma B
For t=2, if |D|+1>p^(k-1), where k=dim_Fp(im L)>=1, every value in im L is attained on a D-dependent tuple.

Proof: for each projective coefficient direction c=[c1:c2] in P^1(D), put M_c=ker(c1 v1+c2 v2). If a value y is missing from every L(M_c), then for each c choose an F_p-linear functional ell_c on im L vanishing on L(M_c) and normalized by ell_c(y)=1. There are exactly p^(k-1) such functionals (y is nonzero). Distinct directions c,d must yield distinct functionals: otherwise ell_c L annihilates M_c+M_d=W (the two kernels are complementary D-subspaces), contradicting ell_c(y)=1. This contradicts |P^1(D)|=|D|+1. Rank zero is immediate.

### Application to finite simple outer automorphism groups
For any nonabelian finite simple S, elementary abelian p-subgroups of Out(S) have rank at most 3 for p=2 and at most 2 for odd p. This is a direct consequence of the classification-based table in A. Lucchini, C. Marion, G. Tracey, *Generating maximal subgroups of finite almost simple groups*, Forum Math. Sigma 8 (2020), Proposition 3.11, Table 2, https://doi.org/10.1017/fms.2019.43 . To check the bounds: the linear and E6 cases have cyclic diagonal and field parts and graph quotient of order 2; the odd-p contribution is at most two and the 2-contribution at most three. Unitary and twisted cases have at most two cyclic factors except the listed orthogonal cases. The latter have outer groups of shapes S4 x C_f, S3 x C_f, D8 x C_f, C2 x C2 x C_f or smaller ranks (including cyclic extensions by C_(2f)); the noncyclic finite factor has 2-rank at most two and odd rank at most one. Remaining table rows are cyclic, products or extensions of at most two cyclic factors, or alternating/sporadic groups with outer order at most four. Rank is subadditive across a normal subgroup and its quotient for elementary abelian subgroups. This uses CFSG, not a new classification claim.

Thus lemma A applies whenever t>=3 or p is odd. If t=2 and p=2, the Guralnick-Hoffman cohomology bound 2s<=r with 2<=r<2+s forces r=2,s=1. Here |D|>=4: if D=F2 then H embeds in GL2(F2), which is solvable, whereas faithful irreducible modules of p-soluble groups have H^1=0 (Detomi-Lucchini-Roney-Dougal, arXiv:1410.7569, Theorem 2.3, and references). For k<=3, |D|+1>=5>2^(k-1), so lemma B applies. This exhausts the critical parameter cases.

Choose w' with dependent coordinates and L(w')=L(w). Any lift y of q'=(w',h) permutes C in the same way as x, and its return automorphism at i has the same outer class as alpha. Multiplying y on the left by an element of factor i can adjust the return automorphism to alpha exactly (the same one-factor adjustment as in Section 2, now on a cycle of length l). The modified action on C has order l|alpha|=p^a. Taking the p-part of the modified lift preserves this p-power order on C. But the lift and its p-part lie in the proper p-power-index preimage of ker(f) semidirect H for a nonzero D-coordinate combination f annihilating w'. This contradicts the local exponent test.

## 4. Scope, checks and next obligation

This proves the exclusion on paper, conditional only on the stated standard structural facts. The rank-three boundary in characteristic two was tested independently in the smallest relevant field D=F4: all 97,155 rank-three F2-linear row spaces on the 8-dimensional binary space M2(F4) map its 76 singular matrices onto all eight possible values. Reproduction: python3 Lucchini/Research/semisimple_crown_rank_check.py. This finite test checks the linear lemma only, not the group-theoretic theorem. The field restriction matters: over F2 a rank-three map M2(F2)->F2^3 with kernel span(E12) has the fiber {I,I+E12}, both nonsingular.

If N normal in G is contained in K and K/N is a product of nonabelian simple groups, then the local exponent test descends provided exp_p(G/N)=exp_p(G): the inverse image of a proper subgroup of p-power index has that same index, and exponent does not increase on passing to a quotient. Therefore such a quotient forces a strict p-exponent loss. In particular a normal p'-subgroup cannot be removed to obtain a kernel of this form, because factoring a p'-subgroup preserves all p-element orders.

Remaining obligation: arbitrary kernels, in particular p-group kernels or kernels with nontrivial solvable radical/central extensions that lose the maximal p-part on quotienting. The proof uses independent inner adjustments on simple factors and cannot be applied to a general kernel by merely replacing it with its composition factors. No final theorem, no formal declaration or linked edge asserted.

Verification: Python finite check executed successfully. Lean/Lake/Elan and GAP absent; git ls-remote fails DNS. Lean verification not run. Independent review required, especially the norm on W/U, cycle-return adjustments and CFSG rank bound. Next commands from a checkout: python3 Lucchini/Research/semisimple_crown_rank_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target, Result and active route remain unchanged.
