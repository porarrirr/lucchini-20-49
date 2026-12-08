# Fixed-space radical obstruction for class-two selective crown kernels

Refs #3, #1, #78, #81, #83. Mathematical research, exploration; target node. This strengthens part B of #83 by replacing the trivial action on K/Z with a fixed-space radical condition. It does not depend on the global abelian-kernel certificates, and does not decide the general class-two membership problem.

## Exact claim

Let D be a finite field of characteristic 2, W=M_2(D) additively, H=SL_2(D) acting by left multiplication, Q=W semidirect H. Let pi:G→Q be onto with finite class-at-most-two 2-group kernel K of exponent dividing 4. Call all 2-elements of Q other than full-rank translations BAD (including identity). Assume every lift of every BAD element has fourth power 1. Write P=pi^-1(W), Z=Z(K), C=[K,K], V=K/Z, U=Z/C. Assume:

* Z is elementary abelian;
* G centralizes C;
* W acts trivially on U.

Then the following hold:
1. W acts trivially on V.
2. The square map sigma:W→V, sigma(w)=x² Z for a lift x of w, is well-defined and has image in V^H. It factors as sigma(w)=lambda(det w) for an additive lambda:D→V^H.
3. In fact im(sigma) is contained in the radical R of the C-valued alternating pairing b restricted to V^H. Thus if that restriction has zero radical, every translation lift has fourth power 1. This includes the case when V is semisimple as an F2[H]-module, without assuming H acts trivially on V.
4. Any order-eight witness requires a nonzero vector v in R whose square in K (well-defined on V because Z is elementary abelian) is nontrivial.
5. For D=F4 under the stated hypotheses, a selective order-eight extension requires dim_F2(V)≥6 and dim_F2(Z)≥5, so |K|≥2048 (and |G|≥31,457,280). This is not a bound for unrestricted kernels or all Lucchini counterexamples.

## Proof candidate

Since K has class at most two and exponent dividing four, C has exponent dividing two, all squares are central and V is elementary abelian. The commutator pairing b:V×V→C is alternating, bilinear, H-equivariant with zero radical. All actions on V, Z, C and U factor through Q. Write elementary abelian groups additively.

**Step 1 (known mixed-norm reduction, #78/#81).** For a lift y of a BAD order-four quotient element q, let alpha=conj(y) on K, A=q on V. For all k, y^4=(ky)^4=1, hence the four-factor norm k alpha(k) alpha²(k) alpha³(k) is 1. Collecting the norm of a product of two elements in K gives
0=sum_{0≤i<j<4} b(A^i v,A^j u)=b(v,(A+A³)u),
since C is centralized by G. Zero radical implies A²=1. Every rank-one translation s is q² for a BAD order-four q: take a nonidentity transvection h with image(h-1)=ker(h-1) equal to the column line of s, and solve (1+h)w=s. Rank-one translations span W, so W fixes V.

**Step 2 (determinant square map).** In P/Z, the kernel V is central elementary abelian and the quotient W elementary abelian. Squaring a lift gives sigma(w) in V, independently of the lift; its polarization is the alternating bilinear commutator map of P/Z. The map sigma is H-equivariant and is zero on rank-one translations because they are squares of BAD quotient elements with fourth-power-one lifts. Put W=D²⊕D², columns u,v. Then sigma(u,v)=B(u,v) where B is F2-bilinear (the cross-polarization), and B(u,v)=0 for D-linearly dependent columns. In particular B is symmetric and D-balanced: expanding B(u+v,u+v)=0 gives symmetry, and expanding B(u+v,a(u+v))=0 gives B(u,av)=B(au,v). If e1,e2 are the standard basis, write u=ae1+be2, v=ce1+de2. The terms on equal lines vanish, and the two mixed terms equal B(e1,(ad+bc)e2), using balance and symmetry. Thus sigma(w)=lambda(det w) for additive lambda(t)=B(e1,te2). Since H preserves determinant and sigma is H-equivariant, every lambda(t) is H-fixed.

**Step 3 (new radical obstruction).** As C and U are W-fixed, W acts on Z by
w(z)=z+L_w(z+C),
where L_w:U→C is linear. The maps L_w are additive in w (because C is fixed), and H-equivariant as a family. Fix k∈K with kZ∈V^H. This coset is now Q-fixed, by step 1. For q∈Q, if g lifts q then delta_q(k)=gkg^-1 k^-1 lies in Z. Its reduction r_q(k)=delta_q(k)+C in U is independent of the lift: conjugation by any element of K changes the deviation by an element of C. The cocycle identity is
r_{qs}(k)=r_q(k)+q r_s(k).
On W this is an additive map, H-equivariant by the cocycle identity and W-triviality on U. Therefore
F_k(w,v)=L_w(r_v(k))
is F2-bilinear and H-invariant, with values in the trivial H-module C.

For a nonidentity transvection h∈H put N=1+h on W. For any w∈W the element q=(w,h) is BAD, q²=Nw. Write alpha=conj(y) for a lift y of q and delta=alpha(k)k^-1∈Z. Since Z is elementary abelian and k^4=1, direct multiplication gives
(ky)^4 y^-4=k alpha(k) alpha²(k) alpha³(k)=(1+alpha²)delta
in additive central notation (the central deviation terms have multiplicities 3,2,1). It vanishes by the BAD hypothesis, so
0=L_{Nw}(r_q(k))=F_k(Nw,w)+L_{Nw}(r_h(k)).
Polarize in w to obtain
F_k(Na,b)=F_k(Nb,a).
There is a short abstract alternative to the trace-determinant classification in #83: H-invariance and h=h^-1 give F_k(Nb,a)=F_k(b,Na). Since the images of the operators 1+h for all nonidentity transvections span W, F_k is symmetric. Its diagonal w↦F_k(w,w) is then additive and H-invariant. Every such map W→C vanishes: it kills im(1+h) for all h, and those images span W. Hence F_k(w,w)=0.

Now take x above any translation w. Its conjugation alpha_x satisfies alpha_x(k)=k delta_w(k). The deviation of alpha_x² at k is
(1+alpha_x)delta_w(k)=L_w(r_w(k))=F_k(w,w)=0.
Thus [x²,k]=1 for every k with kZ∈V^H. Since x²Z=sigma(w) already belongs to V^H, this proves sigma(w)∈R. If b on V^H has zero radical, sigma(w)=0, so x²∈Z and x⁴=1. If V is semisimple as an H-module, V=V^H⊕V_0 with V_0 having no trivial simple summands. For fixed v, the homomorphism b(v,-):V_0→C is H-linear and hence zero. Any vector in the radical of the restricted pairing then lies in the radical of b on all V, which is zero. This proves the semisimple corollary. The same argument applies whenever V^H is a direct summand with a complement having no trivial quotient.

**Step 4 (dimension consequences for F4).** If x⁴≠1, v=sigma(w)≠0 belongs to R. There is a scalar functional on C for which ell=b(v,-) followed by that functional is a nonzero H-map V→F2; it vanishes on V^H. Thus <v>⊂ker ell⊂V exhibits two trivial composition factors. There must also be a nontrivial composition factor: otherwise H acts through a group of upper unitriangular matrices in a composition-series basis, a 2-group, impossible nontrivially for H=A5. If the action were trivial, b on V^H=V would have zero radical. Every nontrivial simple F2[A5]-module has dimension at least four, since A5 is simple and GL_d(2) has no factor 5 for d≤3. Therefore dim V≥6.

W must act nontrivially on Z: otherwise for every x above W and k∈K, alpha_x(k)=k delta with delta∈Z fixed by x, so alpha_x²(k)=k and x²∈Z, implying x⁴=1. Thus w↦L_w is nonzero. If dim U≤3, the H-action on U is trivial by the same GL_d(2) argument; the equivariant additive map W→Hom(U,C) then has trivial target action and vanishes by the transvection-image spanning property, a contradiction. Hence dim U≥4, and since K must be nonabelian (or else V=0 and x⁴=1 under the present hypotheses), dim C≥1. Thus dim Z=dim U+dim C≥5 and |K|≥2^11. Multiply by |Q|=15360 for the stated order bound.

## Boundary example: the radical condition is not automatic

For H=A5 let H permute its six Sylow-5 subgroups by conjugation. On V0=F2^6 use
b0(a,b)=a·b+(sum a_i)(sum b_i),
q0(a)=sum_{i<j}a_i a_j.
The polar form of q0 is b0, alternating and nondegenerate (matrix I+J with J²=0). The H-fixed space is precisely <(1,1,1,1,1,1)> by transitivity. Its restricted pairing is identically zero and q0 on the nonzero fixed vector equals 15 mod 2=1. Thus the necessary nonzero radical vector with nonzero square is compatible with a nondegenerate invariant quadratic space. This is a module-level obstruction to deleting the radical hypothesis, not a selective extension or a counterexample to the target. The example can be realized as the quadratic space of the extraspecial group generated by six involutions with all pairwise commutators equal to a central involution, with H permuting the generators. It does not have the required crown extension.

## Verification and handoff

Exact finite auxiliary checks with Python 3.13.5: 60 SL2(F4) matrices, 15 transvections, 249280 cross-polarization comparisons across 256 trace-determinant scalar pairings, 64 surviving symmetric coefficient choices, 16384 diagonal checks, and the six-point A5 module boundary (all 4096 quadratic polarization checks and 3840 invariance checks). All passed. This is not a GAP search or a verification of the entire group-theoretic proof. Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS. Repository cache, unit tests, and verifier not run. Independent mathematical review #5 required. No formal declarations, graph links, Target, Result, active_route or toolchain changes.

First unresolved mathematical goal: in the nonsplit case with W-fixed U and central C, rule out sigma(W) in the nonzero fixed-space radical, or construct a genuine extension realizing it. In parallel remove W-triviality on U or centrality of C. For formalization, start with the abstract bilinear lemma (transvection-image span plus polarized norm implies zero diagonal), then link the commutator and determinant square maps.

Next: python3 Lucchini/Research/fixed_space_radical_check.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Do not merge before review and required checks. Do not close #1 or #3.
