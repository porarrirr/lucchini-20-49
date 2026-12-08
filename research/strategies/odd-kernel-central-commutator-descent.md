# Odd-kernel descent with crown-central top commutators

Refs #3, #1, #37, #63, #78, #82. Mathematical research / exploration, graph node target (off-route). Paper proof candidate; no Lean verification. The new delta is odd-kernel descent without a top-power homomorphism on the whole Sylow kernel, and without semisimplicity of its commutator module for maximal order eight.

## 1. Hypotheses and claim

Let D be a finite field of characteristic 2, W=M_2(D) additive, H=SL_2(D) acting on the left, Q=W semidirect H. Call all 2-elements except full-rank translations BAD. Let pi:G->Q be onto, K=ker(pi), S a normal Sylow 2-subgroup of K, and P a normal Sylow 2-subgroup of pi^-1(W). Then S<=P, P/S maps isomorphically onto W. Put A=K/S (odd order). In G/S, identify W with P/S and H0 with the preimage of H. Thus G/S=W semidirect H0, H0/A=H; A centralizes W. Assume S has class <=2, m=2^b with b>=2, every BAD 2-element lift has m-th power 1, and a good lift x has x^m!=1 (necessarily order 2m). In particular exp S divides m. Put t=m/2, e=m/4, C=[S,S], B=C^e (subgroup of e-th powers). Collection at exponent m gives exp C | t, so B is elementary abelian. The actions on Z(S), S/Z(S), and B factor through G/S.

**Claim A (arbitrary b):** If both W and A centralize B, there is an extension with 2-group kernel, same Q, same maximal 2-order and same forbidden bounds, of order strictly smaller if A!=1. No hypothesis that k->k^t is a homomorphism on S is required.

**Claim B (b=2):** If W centralizes C (no assumption about A or semisimplicity), the existence of a selective extension in this subclass implies the existence of a 2-kernel extension in the same subclass. In particular a least-order such extension has A=1. This reduces the odd Frattini-cover branch of #37 for class-two exponent-four Sylow kernels with crown-central commutator. For D=F4 the resulting 2-kernel selective extension is a counterexample by #18 if it exists. This note does not establish existence or nonexistence of the resulting 2-kernel extension.

The normality assumptions on S and P match the normalizer reduction #37. They are also preserved by the reductions below. We do not assert the W-centrality hypothesis for all possible kernels.

## 2. A power defect homomorphism with values in B

Assume W centralizes B. For a lift y in P of w in W, put alpha=conjugation by y, z=y^2 in S. Then alpha(z)=z and alpha^2=Inn(z). The class-two formula (uv)^t=u^t v^t [v,u]^(t(t-1)/2) uses a consistent commutator convention (the sign is immaterial on B). All t-th powers of S are central of order <=2. The binomial exponent is e times the odd number t-1. For k in S, (ky)^2=k alpha(k) z. The extra commutator with z in its t-th power disappears: [z,k alpha(k)]^e=[z,k]^e alpha([z,k]^e)=1, since alpha fixes z and centralizes B. Consequently

    f_w(k)=(ky)^m y^(-m)=k^t alpha(k^t) [alpha(k),k]^e.      (1)

This expression depends on w, not the chosen lift: alpha on Z(S) is independent of S, and the commutator factor is independent of inner automorphisms of S since S has class two.

Crucially f_w is a homomorphism even when k->k^t is not. The polarization of k^t alpha(k^t) at k,l is [l,k]^e alpha([l,k]^e)=1. For the last factor define the alternating bilinear pairing b_e(u,v)=[u,v]^e on S/Z(S), with elementary abelian output B (additive notation); it is equivariant and symmetric in characteristic two. As alpha fixes B and alpha^2 acts trivially on S/Z(S), b_e(u,alpha v)=b_e(alpha u,v)=b_e(v,alpha u), so the two cross terms cancel in b_e(u+v,alpha(u+v)). Thus (1) is multiplicative.

For rank-one translations s, both y^m and (ky)^m are 1, hence k^t s(k^t)=[s(k),k]^e belongs to B (the bracket notation means a representative of the action). Since rank-one translations generate W, telescope these differences on Z(S): k^t w(k^t) belongs to B for every w (in fact all intervening W-translates of these differences are fixed). Therefore f_w:S->B is a homomorphism for every w.

## 3. Descent by a Hall complement (Claim A)

Let A0 be an odd Hall complement to S in K, existing by Schur-Zassenhaus. All such complements are S-conjugate (S is soluble), so G=S N_G(A0). Write a good witness x=k y with k in S and y in N_G(A0) intersect P, since x and k are in P. Normality of P and normalization of A0 give [y,A0]<=P intersect A0=1. If A centralizes B, equation (1), or conjugation equivariance of its definition, gives f_w(k^a)=f_w(k) for a in A0. Thus f_w is an A0-invariant homomorphism, and every value in its image has a representative c in C_S(A0). For completeness, if L=ker f_w, k normalizes the coset quotient modulo L under A0. The subgroups A0 and k A0 k^-1 are Hall complements to L in L A0 and are conjugate by L, so the coset Lk contains an element centralizing A0 (normalizing A0 is equivalent to centralizing it inside S). This is the standard coprime fixed-point lifting lemma, here with explicit proof.

It follows (cy)^m=f_w(c)y^m=f_w(k)y^m=x^m!=1. Hence N=N_G(A0) contains a witness over the same w. It surjects onto Q since G=SN, S<=K. Quotient N by its normal odd subgroup A0; the kernel over Q is (N intersect K)/A0 isomorphic to C_S(A0), a subgroup of S. Every 2-element downstairs lifts to a 2-element of the same order (Sylow subgroup of preimage of its cyclic subgroup), so all BAD bounds descend and the witness retains order 2m. W-centrality of its top commutator is inherited, since its derived subgroup is contained in C and its e-th powers are contained in B. If A!=1 the order decreases. This proves Claim A.

Notice that even with B nontrivial and f_w nonzero, descent works. Only the defect, not the top-power map on S, has to be a homomorphism.

## 4. Remove the extra condition on A for m=4 (Claim B)

Minimize order among selective extensions satisfying section 1 with b=2 and W centralizing C=B. All witnesses over W belong to P. In this minimal group A<=Phi(H0): otherwise a proper supplement D0<H0 to A gives the smaller subgroup of G above W semidirect D0 in G/S, still surjecting Q, containing P and the witness, and preserving S and all hypotheses.

Since A is normal in G/S and odd, averaging on the F2-vector space C gives the invariant direct decomposition C=C^A direct_sum [C,A], both summands G/S-invariant. If both nonzero, quotient G by one of them not containing the particular nonzero x^4 (they intersect trivially). Quotienting by a 2-subgroup of C preserves the witness, the order bounds (all 2-element lifts exist in the quotient preimage), the class/exponent bounds, the normal S and P, the same A, and W-centrality of the new commutator. This contradicts minimality. Therefore either A centralizes C, in which case Claim A applies, or C^A=0. The case C=0 is covered by Claim A.

For the latter case, extend the mixed-norm argument of #78 from H to the odd Frattini cover H0. We give the details to avoid assuming its semisimplicity. Let V=S/Z(S), b:V x V -> C the alternating commutator with zero radical (here e=1). For a D-line L in D^2, let W_L consist of matrices with columns in L, and U_L be the subgroup of H fixing L pointwise. For each nonidentity h in U_L choose an involution h0 above it in H0; such a lift exists because the kernel A is odd. For any s in W_L choose v with (1+h)v=s (image and kernel of h-1 are L). Then q=v h0 in G/S has square s and order dividing 4. Every lift of q in G is a 2-element and projects to BAD in Q, so for any lift y, (ky)^4=y^4=1 for all k in S. Put R=q on V, T=h0 on C (W centralizes C, T^2=1). Collecting the norm word k alpha(k) alpha^2(k) alpha^3(k), identically 1, and polarizing gives

    sum_(i<j) b(R^i u,R^j v)=0,
    b(u,(1+R^2)v)=(1+T)b(u,(1+R)v).                 (2)

For the second equality, expand the first as (1+T+T^2)b(u,Rv)+(1+T)b(u,R^2v)+b(u,R^3v)=0 and replace v by R^-1 v. Thus b(V,(1+s)V) is contained in E_L=intersection of im(1+h0) on C over the chosen h0 above all nonidentity h in U_L. Each E_L is fixed by every such h0, because (1+h0)^2=0 on C. For distinct lines L,L', the chosen involutions together generate H0: their images generate H by upper/lower elementary matrices and A<=Phi(H0). Consequently E_L intersect E_L' lies in C^H0<=C^A=0. Since W is abelian, b(V,(1+s)(1+s')V) lies in both E spaces for s in W_L and s' in W_L'. Zero radical gives (1+s)(1+s')V=0.

For s,s' in the same W_L, use q above and q'=s'q, which commutes with s' and has square s, and also projects to BAD. The norm identities on V for q,q' subtract to (1+s)(1+s')q=0. Hence the same product vanishes. Rank-one translations generate W, so J^2 V=0 for the W augmentation ideal J and (1+w)=sum_i (1+s_i) on V whenever w=sum_i s_i is a rank-one decomposition.

Now (1) actually vanishes for every w: for each rank-one s_i, the two factors cancel by the BAD condition. The first factor k^2 w(k^2) is the product of the corresponding factors for the s_i (telescoping and W acting trivially on C). The bracket factor b(kZ,w(kZ)) is the sum of the corresponding brackets for s_i by J^2 V=0 and bilinearity. They cancel. Thus every translation lift has fourth power independent of its S representative. In G=S N_G(A0) as above write x=k y with y in the normalizer; y^4=x^4!=1. Quotient by A0 again gives a smaller selective extension, contradiction if A!=1. This proves Claim B.

## 5. Limits and check

The argument uses no result of the abelian global calculation. It complements #63 (whole top-power homomorphism), #78 (2-kernel semisimple commutator), and #82 (central derived subgroup). For higher m, Claim A still works with only W and A acting trivially on C^(m/4); the mixed argument in Claim B has only been proved here for m=4. For m=4, the surviving odd-kernel branch of a least-order class-two obstruction must have nontrivial W action on C, or fail the normalizer assumptions before reduction. The nonabelian 2-kernel global membership in #74 remains unresolved; no claim about arbitrary higher-class kernels or the full conjecture.

Regression: python3 Lucchini/Research/odd_central_commutator_check.py, Python 3.13.5. Two exact class-two examples (D8 x Q8 with order-three action, and D8^3 modulo diagonal central involution with cyclic permutation) test (1) and its homomorphism/equivariance. First: 4096 ordered pairs, nonzero defect, every defect value has odd-fixed representative. Second: 65536 ordered pairs, commutator module has no odd-fixed vector and nonzero defect image, showing why the general homomorphism alone does not prove fixed-point descent without the extra crown constraints. These are not full-crown examples and not counterexamples to 20.49. No GAP library search.

Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS. Repository cache/tests/verify.py not run; no formal declarations or graph changes. First unresolved goal: handle nontrivial W action on C for odd Frattini covers, and decide the fixed-Q class-two doubled-log membership (#74). For independent review first check (1) and the Hall complement descent, then the lifting of involutions and intersection argument in (2). Next commands: python3 Lucchini/Research/odd_central_commutator_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target/Result/active_route unchanged. Do not close #1 or #3.
