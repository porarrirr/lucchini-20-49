# Agent 04: constructive lifting of selective class-two kernels

Refs #1, #3, #5, #18, #65, #74, #93, #96, #125, #126, #131, #133, #136. Graph node target (exploration); primary role mathematical research. Paper proof, independent review and Lean verification pending. No changes to the selected route or fixed target.

## 1. Exact lifting theorem (no Smith normal form)

Let rho:F -> Q be an epimorphism with R=ker rho free of finite rank and Q finite. Let B be a conjugacy-invariant subset of Q containing 1, all of whose elements have order dividing 4. Let X in F satisfy rho(X)^2=1, and t=X^4 in R. Suppose a finite quotient E of F over Q has kernel K of nilpotency class at most two and exponent dividing 4, every f with rho(f) in B satisfies f^4=1 in E, and t is nontrivial in E. Then, for each integer b>=2, there is a finite quotient E_b of F over Q with a class-at-most-two 2-kernel K_b of exponent dividing 2^(b+1), such that

    f^(2^(b+1))=1 in E_b for every f with rho(f) in B;
    X^(2^(b+1)) != 1 in E_b.

In particular X has order exactly 2^(b+2), and b=2 yields the order-16 witness. This is a group construction, not a claim that an arbitrary quotient of E has larger exponent. E_b can be taken to surject onto E over Q.

Proof. Since K has class at most two and exponent dividing 4, collection of (uv)^4 shows [u,v]^6=1; also [u,v]^4=1, hence [u,v]^2=1. Thus squares are central and of order dividing 2, as are commutators. C=Phi(K)=K^2[K,K] is elementary abelian and central, and V=K/C is elementary abelian. This also works when K is trivial or abelian. Write d=dim V, c=dim C. Choose a basis of V, lifts in K, and a basis of C. Collect products of the ordered lifted basis elements, with exponents 0 or 1: the carry when two equal basis elements occur gives its square in C; the inversions give central commutators. Consequently K is isomorphic to the group on F2^d x F2^c with law

    (a,z)(a',z')=(a+a', z+z'+omega(a,a'))

for a bilinear omega. More explicitly omega has the squares on the diagonal and commutator entries on one triangular half. This argument does not assume that K splits over C.

Choose an integral bilinear lift Omega of omega by lifting each coefficient to 0 or 1. For m=2^b, let H_b=(Z/m)^d x (Z/m)^c with the same bilinear group law using Omega. Bilinearity gives associativity, identity (0,0), inverse (-a,-z+Omega(a,a)), and central commutators. Coordinate reduction mod 2 is a surjective homomorphism H_b -> K. For any k>=0 the power formula is

    (a,z)^k=(k a, k z + binom(k,2) Omega(a,a)).

All elements have 2m-th power 1. More importantly, for n=m/2 and b>=2,

    h^n=1 in H_b  iff  red_2(h)=1 in K.                 (A)

Indeed if a is odd in some coordinate, n a is nonzero mod m. If every a coordinate is even, Omega(a,a) is divisible by 4, and binom(n,2) has 2-adic valuation b-2 (including b=2). The correction therefore vanishes mod m; n z is zero precisely when z is even in every coordinate. This proves (A), with no assumption on the choice of integral lifts.

The original map R -> K is surjective because E is a quotient of F over Q. R is free, so choose arbitrary lifts into H_b of the images of a free basis of R. These extend to a homomorphism phi_b:R -> H_b whose reduction is the original map. Let N=ker phi_b. It is normal in R, not necessarily F-normal. Choose one representative g for each coset of R in F and put N_b=intersection_g g N g^-1. This is the full F-normal core of N, since N is R-normal. It contains gamma_3(R), and R/N_b embeds into a product of |Q| copies of H_b. Thus E_b=F/N_b is finite over Q, with class-at-most-two 2-kernel of exponent dividing 2m. Also N_b is contained in ker(R->K), so E_b surjects onto E.

For forbidden f, the element s=f^4 belongs to R and has trivial image in K; the same is true for every F-conjugate of s because E is a quotient of F. Apply (A) to phi_b(g^-1 s g): each is killed by n. Hence s^n belongs to N_b and f^(4n)=1 in E_b. Since t has nontrivial image in K, (A) gives phi_b(t)^n !=1; hence t^n is not in N_b (already in the identity coordinate). Finally 4n=2m, and X^2 lies in the kernel, giving the claimed exact order. QED.

Size bound: put k=d+c=log2 |K|. The product embedding reduces mod 2 to the graph of the conjugation actions of the coset representatives on K, of size |K|, rather than an arbitrary tuple of |Q| independent K-coordinates. Each reduction fiber in H_b has size 2^((b-1)k). Therefore

    |K_b| <= 2^(k * (1+(b-1)*|Q|)).

No small-size or minimality claim. This avoids constructing the full rank-22529 or rank-30721 free exterior square. It is a direct group-theoretic alternative to the additive character construction in #131, not a new replay of its certificate.

## 2. Independent audit of #74

Let L=R/gamma_3(R), A=L_ab, C0=[L,L]=exterior^2 A, S={image of f^4: rho(f) in B}, D_n=<s^n:s in S>. S is F-conjugacy-invariant and includes fourth powers of every element of L. In particular D_n is normal in F/gamma_3(R). Free class-two L has torsion-free A and C0.

Nesting: if t^2=product s_i^2 (include inverses in S), u=product s_i, then t and u have the same A-coordinate by cancellation of 2. The element d=t u^-1 is central, and collection gives d^2 equal, up to inverse, to a product of commutators of s_i. Write B0=image(D_1 in A). Thus 2d lies in exterior^2 B0. Normality gives B0 wedge A <= D_1 intersect C0. Smith coordinates d_i e_i for B0, with d_i=0 beyond its rank, show the coefficient of exterior^2 B0 in position ij is a multiple of d_i d_j; that of B0 wedge A is gcd(d_i,d_j). Every even multiple of d_i d_j is divisible by 2 gcd(d_i,d_j): if the gcd is even then d_i d_j/gcd is even; if odd use the evenness of the coefficient. If either d_i=0 the first coefficient is zero. Torsion-free cancellation in C0 now gives d in B0 wedge A, hence t in D_1. No assumption of saturated B0 is needed. This verifies the precise implication and not its converse (D8 example in #74). In the application where S contains all fourth powers, section 1 also gives an independent proof of the contrapositive: K=L/D_1 has exponent dividing four, so lift the free class-two generators of L to H_2 (which has class at most two). This homomorphism kills every s^2 by (A) and detects t^2 whenever t survives in K. For arbitrary S without the fourth-power hypothesis, use the Smith proof above; this constructive alternative does not claim that K then has exponent four.

Even scaling: in rational class-two BCH coordinates write J=span_Z log S. For each s_i,s_j, normality provides the central element [s_i,s_j]^n in D_n by taking the difference of two conjugates of s_i^n. Also log(s_i conjugated by s_j)-log(s_i) is their bracket up to sign, so J contains all such brackets. For even n the cross term n^2/2 times a sum of these brackets is an integral multiple of n. Thus log(D_n)=nJ: one inclusion by collection, the other by collecting a product of powers and cancelling the cross terms by central elements in D_n. Injectivity of log and cancellation of n in the rational vector space give t^n in D_n iff log t in J, independently of positive even n. This independently checks the necessary #65 scaling, including the factor 1/2; the n=1 step cannot be obtained just by cancelling this factor.

For doubled-log lambda=(a,2c0), the lattice spans of lambda(S) contain 4(A direct_sum C0): lambda(x_i^4)=4e_i and lambda((x_i x_j)^4)-lambda(x_i^4)-lambda(x_j^4)=4(e_i wedge e_j). Thus reduction mod 4 is exact for the even test. Merely reducing mod 2 is not sufficient. No quotient by the full parity relation space or omitted global conjugates is licensed by these arguments.

## 3. Application to fixed Q and latest evidence

Q=(F4^2)^2 semidirect SL2(4), order 15360; use the forbidden set and normalized marking in #18. Every forbidden element has order dividing 4, identity is forbidden, good translations have order 2. The cover F=Z*C3*C5 has free finite-rank R by Kurosh (rank 22529), since the two torsion factors embed into Q. The normalized odd witnesses can be chosen by taking an exponent-minimal full-exponent subgroup, conjugating independently and using coprime powers of the odd witnesses, then normalizing the good translation by the multiplicity automorphism. The minimum subgroup still surjects Q by #18's argument: its H-image contains orders 3 and 5, hence all A5; its W-intersection contains a good translation, forcing all W by simplicity of V and End_H(V)=F4. The cocycle evaluation argument of #18 proves Q is not two-generated. Conversely, any such selective extension forces all full-exponent subgroups to surject onto Q, giving the target refutation. This uses exponent as lcm of element orders, not necessarily a single element order.

The class-two universal quotients at a>=3 have parameter n=2^(a-3), kernel exp dividing 4n. The a=3 survivor lifts to a=4 by section 1, and all a>=4 share the same verdict by section 2. Hence a single exponent-240 test decides existence of any selective extension of this fixed crown with class-at-most-two 2-kernel. This is not a reduction of all finite groups or all higher-class kernels.

#93 reports a global exponent-120 survivor with kernel of order 2^239; #133 reports independent complete dual certificate replay. #96 alone was incomplete; its necessary-condition survivors must not be substituted for #93/#133's full checks. #131 gives an independent additive lift. If the #93/#133 certificate and its completeness arguments are accepted, the theorem here constructs an exponent-240 counterexample, indeed one at every exponent 15*2^a, a>=3. The #93 marking is a free rank-three cover, not the normalized free product; apply the normalization above to its selective group first, or use its free rank-three R directly for the construction. Do not identify the raw Schreier bases. I did not independently replay the global certificate in this turn and claim no Lean-verified endpoint. The generic conditional formalization in #126 does not certify the concrete witness.

## 4. Verification / handoff

Executed the companion standard JavaScript regression in V8: all 16 binary bilinear forms in dimension two with scalar center, all coordinates for b=2,3,4, 74,752 power comparisons (each also compares repeated squaring, the exact reduction criterion and exponent bound), plus 4,800 deterministic reduction and 4,800 associativity comparisons. This is an auxiliary check of (A), not a GAP search or a global crown calculation. No child agents. Python 3.13.5 available; Lean/Lake/Elan/GAP absent; git ls-remote failed: Could not resolve host: github.com. Repository cache/tests/verifier not run. No formal declarations, graph changes, Target/Result/active_route or verification changes.

Reproduce from checkout:

    node Lucchini/Research/constructive_exponent_lift_agent04.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved formal goal: define the bilinear group over ZMod (2^b) and prove the exact power/reduction lemma (A), including b=2, then use freeness of R and a finite intersection of conjugate kernels. For the actual target, formalization of #93/#133's exponent-120 certificate and integration with #126 is shorter than materializing the larger lifted group; the present theorem is independently useful for #74. Do not close #1/#3 or mark the target formal.
