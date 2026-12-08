# Two-step center action excludes the remaining (9,2) profile

Refs #1, #3, #18, #90, #92, #104 (graph node target; exploration). Mathematical research. Paper proof candidate, not Lean-verified.

## Statement

Let D be a finite characteristic-two field of order at least four, H=SL2(D), W=M2(D) additively, and Q=W⋊H acting on columns by left multiplication. Let pi:G→Q be onto with finite class-at-most-two 2-kernel K of exponent dividing four. Write A=Z(K), C=K', V=K/A. Assume C is G-central, every lift of a BAD 2-element has fourth power one (BAD means every 2-element except full-rank translations), and Q acts trivially on V.

**Claim 1:** If A is elementary abelian and the augmentation ideal J of F2[W] satisfies J²A=0, every translation lift has fourth power one. The H-action on A can be nonsemisimple and the W-action on A can be faithful.

**Claim 2:** Suppose additionally C has order two and every nonzero Q-invariant subgroup of A contains C. If the H-composition series of the abelian 2-group A has exactly one trivial composition factor, then A is elementary abelian and J²A=0. Hence no selective order-eight witness exists.

For D=F4 this excludes the (log2|A|,dim V)=(9,2) minimum profile in #90, without assuming a center-trivial summand as in #104. Together with #104, conditional on the fixed-Q abelian exclusion and the earlier minimum-profile argument of #90, the central-derived class-two exponent-four branch requires |K|≥4096 (|G|≥62,914,560). No claim concerning arbitrary class-two or higher-class kernels or the target itself.

## 1. A two-step center forces a polarized deviation identity

Assume Claim 1's hypotheses. Use additive notation in A. Fix an arbitrary k∈K and put d_g=gkg^-1 k^-1∈A; this exists since the whole group acts trivially on V. Conjugation acts on A through Q and

    d_(gg') = d_g + g d_(g').

For g∈K, d_g∈C. Accordingly d modulo C descends to a crossed homomorphism on Q. For w∈W put Delta_w=w-1 on A. Define, using any lift t~ of t,

    B(w,t)=Delta_w d_(t~).

It is independent of lift because Delta_w C=0. It is binary bilinear: Delta_(w+w')=Delta_w+Delta_w' since J²A=0; the crossed homomorphism identity and Delta_w Delta_t=0 yield additivity in t. Its image is in A^W. It is H-equivariant: for a lift g of h, the cocycle identity gives d_(g t~ g^-1)=h d_(t~)+(1-ht)d_g, where in this last term ht denotes the conjugate h t h^-1∈W (not the product h*t). Applying Delta_(h t' h^-1) for an arbitrary t'∈W kills the second term by J²=0, yielding B(hw,ht)=h B(w,t), where hw and ht now denote the H-action on matrices.

The diagonal B(w,w) is in C: since w has order dividing two, (t~)²∈K, and d_((t~)²)=(1+w)d_(t~)=B(w,w). The equalities here are in A of exponent two.

Let h be a nonidentity transvection, N=1+h on W. Every q=(w,h) is a BAD 2-element and q²=Nw. For any lift y of q, y^4=(ky)^4=1. The fourfold norm k alpha(k) alpha²(k) alpha³(k) (alpha=conjugation by y) is therefore one. Each alpha^i(k) equals k times a central correction in A, so collection, using k^4=1 and exponent two in A, gives

    0=(3+2q+q²)d_y=(1+q²)d_y=Delta_(Nw)d_y.

Choose y=w~ h~. By the cocycle identity, d_y=d_(w~)+w d_(h~). Since J²A=0, the last identity is

    B(Nw,w)+Delta_(Nw)d_(h~)=0.

The second term is linear in w. Polarizing at w,t thus gives

    B(Nw,t)=B(Nt,w).                     (1)

In particular, if t∈ker N, B(Nw,t)=0. The image and kernel of N on W are both matrices whose columns lie in the fixed D-line of h. Thus B(s,t)=0 whenever s,t have columns in a common D-line. This follows from (1), not just equivariance.

## 2. Kill every diagonal value, including nonsplit H-modules

Write W=T⊕T by columns, T=D². Put B_12(a,b)=B((a,0),(0,b)), B_21(b,a)=B((0,b),(a,0)), and P(a,b)=B_12(a,b)+B_21(b,a). By the central-diagonal property and polarization, P(a,b)∈C.

For a transvection h, also write N=1+h on T. Apply (1) to w=(a,0), t=(0,b):

    B_12(Na,b)=B_21(Nb,a).

Hence B_12(Na,b)+B_12(a,Nb)=P(a,Nb). On the other hand H-equivariance and bilinearity give

    (h-1)B_12(a,b)
       = B_12(Na,b)+B_12(a,Nb)+B_12(Na,Nb)
       = P(a,Nb),                        (2)

since Na,Nb lie on a common line. Thus, for every a,b, the image of B_12(a,b) in A/C is fixed by all transvections, hence by H. Because C is H-trivial, for any such element z the map h↦h z-z∈C is a homomorphism. H=SL2(D) is perfect for |D|≥4 (elementary matrices generate; each upper or lower unipotent is a commutator with a diagonal matrix whose squared scalar differs from one). Consequently z itself is H-fixed. Equation (2) now implies P(a,Nb)=0. As the transvection images cover all vectors of T, P=0.

The pure-column diagonal values are zero by the common-line vanishing after (1). Together with P=0 this proves B(w,w)=0 for all w. Since k was arbitrary, d_((w~)²)(k)=1 in multiplicative notation for every k∈K. Therefore (w~)²∈A, and A elementary implies (w~)^4=1. This proves Claim 1. In particular one must not assume that B itself is alternating merely because its diagonal lies in C; the BAD polarization and perfectness are the key steps.

## 3. Why the two-step condition is automatic with one trivial center factor

Assume Claim 2's hypotheses, initially allowing exponent four in A. If 2A≠0, then 2A contains C by minimality. Also A/A[2]≅2A equivariantly, and 2A⊆A[2] because the exponent divides four. Thus the H-composition factors of A include two trivial factors, contradiction. Hence A=A[2].

We give the augmentation argument explicitly. For a D-line L, W_L consists of matrices with columns in L. For every s∈W_L choose a transvection h with image(1+h)=L and q=(u,h) with q²=s. For t∈W_L, tq has the same square. On A the BAD norm operators of both q and tq vanish by applying the fourfold norm to elements of A. Their difference is (1+s)(1+t)q, so Delta_s Delta_t A=0 for s,t∈W_L. Now write matrices by rows (u,v), u,v∈D². The pure-row augmentations X(u),Y(v) satisfy X(u)X(u')=Y(v)Y(v')=0 and are additive. Every Delta_(u,v)=X(u)+Y(v)+X(u)Y(v). Thus J³A=0. The other lines give X(u)Y(lambda v)=X(v)Y(lambda u); taking lambda=1 and then arbitrary lambda shows that the mixed products are symmetric and D-balanced. In particular the conjugation action of h=[[a,b],[c,d]] on X(u)Y(v) is X(au)Y(dv)+X(bv)Y(cu)=X(u)Y((ad+bc)v)=X(u)Y(v). (All equalities here mean operators on A.) Thus H centralizes the image of J² in End_F2(A), as in #92.

If any such operator M is nonzero, its image is H-invariant and W-fixed by J³A=0, hence Q-invariant, and contains C. Moreover M²=0. Its image is inside its kernel, and A/ker M is H-isomorphic to im M. Therefore the H-composition factors of A include the trivial factor in im M twice. Contradiction. So J²A=0 and Claim 1 applies.

## 4. The minimum profile consequence for F4

Use the least-order central-derived class-two exponent-four selective quotient over Q from #90, conditional on the fixed-Q abelian-kernel exclusion (e.g. #66). In the nonabelian quotient, C has order two and every nonzero normal subgroup of the kernel contains the fixed surviving fourth power, which generates C. The quotient therefore satisfies Claim 2's minimality condition on A.

For the (9,2) profile, H=A5 acts trivially on V of dimension two because A5 is simple and GL2(2) has order six. W acts trivially on V, either by the mixed-norm lemma in #90 or since the representation of W is H-invariant and [H,W]=W. By #90 at least two nontrivial H-composition factors occur in A; each has binary dimension at least four. Since log2|A|=9 and C is trivial, there are exactly two dimension-four factors and precisely one trivial factor. Claim 2 excludes the profile.

#90 bounds the minimum at 2^11 and lists only (9,2) and (5,6) at equality; #104 excludes (5,6). The new result excludes the other one, so the minimum in this subclass is at least 2^12, conditional on those arguments and the abelian exclusion. |Q|=256*60=15360. The total-order bound is consequently 62,914,560. More generally, any nonabelian least-order central-derived selective quotient with trivial Q-action on V needs at least two trivial H-composition factors in its center, unless one of the stated hypotheses is dropped. This does not establish that a larger example exists.

## 5. Verification and handoff

Python 3.13.5 exact binary regression, Lucchini/Research/center_two_step_check.py. It tests all H-equivariance equations, the condition B(w,w)∈C, and every transvection polarization on basis pairs for four target modules. Ranks before/after adding BAD polarization: scalar 56/58 (64 variables), trivial+natural 312/314 (320 variables), dual affine 312/314 (320 variables), two trivial+natural 370/372 (384 variables). In all four cases adding all central diagonal-zero rows increases rank before polarization, and does not increase it afterward. All 60×60 action products are checked on each module basis. The dual affine action also admits no H-invariant functional restricting to the identity on C (separately checked on its 16 candidate functionals), so it is a nonsplit control. This is not a group-extension enumeration or proof of the target; the abstract proof above is the claim, the calculation tests its linear consequences.

Lean/Lake/Elan/GAP unavailable; git ls-remote failed DNS. Cache, repository tests, Lean and verifier not run. No formal declaration, graph promotion, active-route, Target, Result, toolchain or verifier changes. Independent mathematical review #5 required.

First mathematical goal: remove the condition J²A=0 when a minimal center has two or more trivial H-factors, or handle a nontrivial H-action on V by replacing the fixed-k deviation identity with an equivariant family. In parallel the exact universal class-two membership calculation #74/#96 is still unresolved. First formal goal: the crossed homomorphism B polarization (1), then the perfect-H argument in (2). Reproduce:

    python3 Lucchini/Research/center_two_step_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Do not close #1/#3 or merge before independent review and verification. No complete solution.
