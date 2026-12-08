# An augmentation-module obstruction for odd-degree SL2 crowns

Refs #3, #1, #56, #61, #62; graph node target, exploration. Primary role: mathematical research. Proof candidate, not Lean-verified. This addresses the odd-degree branch left by the fixed-F4 calculations, not their independent reproduction.

## 1. Involution lifting theorem

Let q=2^f with f>=3, H=SL2(F_q), and let E -> H be any finite extension with abelian 2-group kernel K. Write K additively, with its well-defined H action by conjugation, and let A=[K,H]=sum_{h in H}(h-1)K.

**Claim:** if A has no trivial F2H composition factor, every involution of H has an involution lift in E. More generally, for every involution b the same conclusion follows if A^b=(1+b)A. Consequently if E has an involution with no involution lift, A has a trivial composition factor but has no trivial quotient, and |A|>=2^(2f+1).

Here a composition factor of a finite abelian 2-group with H action means a simple ZH-module in a finite composition series; each such module is an elementary abelian 2-group, hence a simple F2H-module. No semisimplicity or homocyclic assumption on K is made.

### Step A: central quotient and torus

The quotient E/A is a central extension of H by B=K/A. Let U be the upper unipotent subgroup of H, identified with (F_q,+), and consider its full inverse image in E/A. For u in U define sigma(u)=y^2 mod 2B in B/2B, where y is any lift of u. This is well-defined: B is central and replacing y by yk adds 2k to its square.

Commutators of lifts lie in B and have order dividing two, because a lift's square lies in the center. Their image in B/2B is alternating and biadditive in u,v, by the class-two commutator identities. The square identity says that sigma(u+v)+sigma(u)+sigma(v) is this bilinear form (sign is irrelevant mod 2B). Thus sigma is a quadratic map on the F2-space U, with sigma(0)=0.

The diagonal torus diag(t,t^-1) conjugates u to t^2 u. Squaring is a bijection on F_q^*, so the torus is transitive on U minus zero. It acts trivially on B, by centrality, so sigma takes a single value c on all nonzero vectors. Choose three F2-linearly independent x,y,z in U. Its polar form has values beta(x,y)=beta(x,z)=beta(x,y+z)=c, while bilinearity requires beta(x,y+z)=c+c=0. Hence c=0.

Every nonidentity involution in H is conjugate to a nonzero element of U (Jordan form; normalize the GL2 conjugator determinant using a scalar square root). In E/A every lift of such an involution has square in 2B; adjusting by a suitable element of B gives an involution. Lift back to y in E. We have y^2 in A and b fixes y^2.

This argument does not use a Schur multiplier table or assume a section over H. The dimension f>=3 is essential to the elementary quadratic argument: in dimension 2 the nonzero-constant quadratic form exists.

### Step B: all nontrivial simple modules are free on an involution

By the standard finite SL2 defining-characteristic representation classification (Steinberg tensor product theorem), over the splitting field F_q every irreducible is a tensor product over a subset of the f Frobenius twists of the natural two-dimensional module; the empty subset gives the trivial module. Reference: G. Nebe, *Orthogonal representations of SL2(q) in defining characteristic*, https://doi.org/10.1007/s13366-024-00763-w, section on irreducible modules. The finite-field descent below uses the standard Galois-orbit description of irreducibles over a finite base field.

On any nonidentity involution b, each natural twist is the free rank-one F_q[C2]-module: b has one Jordan block of size 2. The tensor product of a free C2-module with any module, with diagonal action, is free. Explicitly the map on the regular factor g tensor v -> g tensor g^-1 v converts diagonal action to action on the first factor only. Thus every nontrivial simple F_qH-module restricts freely to <b>. A nontrivial simple F2H-module becomes a direct sum of nontrivial Galois-conjugate simples over F_q. Equality ker(1+b)=im(1+b) therefore descends to F2 (rank is preserved under scalar extension).

The norm-surjectivity property M^b=(1+b)M is closed under extensions of finite abelian 2-groups with b action. Indeed if 0 -> M1 -> M -> M2 -> 0 is exact and the property holds on both ends, take a fixed element a of M. Its image is the norm of an element of M2; lift that element to v of M. Then a-(1+b)v is fixed in M1, so is a norm from M1. This proves the property for M. Induction on a composition series of A proves A^b=(1+b)A if no factor is trivial. This proof accommodates cyclic factors of order four or higher in A itself.

Choose a in A with (1+b)a=-y^2. Then (ay)^2=1 by the usual semidirect square collection identity, and ay still maps to b. This proves the lifting claim.

### Step C: augmentation structure and size bound

H is perfect for f>=3: the upper and lower unipotent subgroups generate H by elementary row operations, and all their elements are commutators with a diagonal torus element whose squared scalar is not 1. Hence the augmentation ideal I of ZH satisfies I^2=I. Indeed modulo I^2 the map h -> h-1 is additive under multiplication and factors through H_ab, so every generator vanishes. Consequently A=IK=IA=[A,H]. In particular A has no nonzero trivial quotient, even if it has a trivial composition factor. If all composition factors were trivial, I^n A=0 for the composition length n, contradicting IA=A unless A=0.

A nontrivial irreducible F2H-module has dimension at least 2f. To see this, let d be the orbit size of its nonempty subset of Frobenius twists under cyclic shift of the f labels. Then d divides f, and the subset has size s>=f/d, because a pattern with period d repeats f/d times. Over F_q each constituent has dimension 2^s, so the F2 dimension is d*2^s >= d*2^(f/d) >= 2f. This uses 2^r>=2r for r>=1. The one-label orbit realizes equality.

If an involution fails to lift, Step B forces a trivial composition factor in A, and A=IA forces at least one nontrivial factor. Therefore |A|>=2^(2f+1). It is not a direct sum of simple H-modules (it has a trivial factor but no trivial quotient).

For the useful refinement when 2K has nontrivial H action, it contains a nontrivial composition factor: otherwise the action would factor through a 2-group of filtration-preserving automorphisms inducing identity on all factors, contrary to H perfect (equivalently apply I^n to 2K and I^2=I). If K has exponent 4, multiplication by 2 maps K/2K onto 2K equivariantly, so K contains at least two nontrivial composition factors. Together with the forced trivial factor, |K|>=2^(4f+1). In general exponent 2^k, if H acts nontrivially on 2^j K, there exists a nontrivial factor in some layer 2^i K/2^(i+1)K, i>=j. The maps by doubling powers from each earlier layer onto that layer force a nontrivial factor in each of i+1 layers. Thus |K|>=2^(2f(j+1)+1).

## 2. Application to the remaining abelian crown branch

Let W=M_2(F_q) additively, Q=W semidirect H with H acting by left multiplication. Good 2-elements are invertible translations in W; every other 2-element is bad (including identity). Assume a finite epimorphism G -> Q has abelian 2-kernel K of exponent m=2^k, all bad lifts have order dividing m, and some good lift has order 2m. Necessarily k>=2 since Q itself has bad elements of order four.

By the independent candidate #61, under exactly these assumptions every lift of a nonidentity involution of the embedded H has order m. (Its proof uses the checked 64-relator certificate for the split S3 restriction; this application is conditional on that mathematical/computational result.) In particular no involution lifts to an involution. Applying Section 1 to the preimage of H yields:

* A=[K,H] must contain a trivial F2H composition factor despite [A,H]=A. This excludes all kernels with no trivial composition factor below the maximal trivial quotient, not only kernels with trivial H action.
* For every f>=3, |K|>=2^(2f+1). For f=3 this is 128. If the exponent-four compressed kernel has nontrivial H action on 2K, then |K|>=2^(4f+1), or 8192 at f=3.
* More precisely, for every b of order two, A^b/(1+b)A must be nonzero. This is a screening test on a proposed module, rather than a full global extension search.

This is uniform in f, including all odd prime degrees left by #56. It does not assert that the original conjecture reduces to this branch, or that this branch is excluded without the stated module condition. The result is compatible with #62's local S3 constructions (f=1). No need to assume W acts trivially on K, and no claims about class-two nonabelian kernels are made.

## 3. Refutation checks and limitation of the route

The stronger claim that every abelian-kernel extension of SL2(8) has an involution lift is false. Let C=<b> be an involution subgroup, and embed H in the permutational wreath product C wr Sym(H/C) by the usual coset-label construction. Pull back the epimorphism C4 wr Sym(H/C) -> C2 wr Sym(H/C) along this embedding. The resulting E -> H has elementary abelian kernel C2^[H:C]. Each involution h fixes a coset rC with r^-1 h r=b, because all involutions are conjugate. Every lift has an odd C4 label on that slot, so its square is nonidentity, and its fourth power is identity (the square belongs to the elementary abelian kernel). Thus no involution lifts. This is an explicit group construction, not a counterexample to Lucchini 20.49 or a selective crown extension: no translation witness is present. The numerical check below verifies the fixed coset mechanism on all 63 involutions of SL2(8). In particular, perfectness of H alone is insufficient for the lifting argument.

## 4. Verification and handoff

Companion script Lucchini/Research/odd_degree_involution_check.py ran in Python 3.13.5. It uses only exact F2 bitset elimination and F8 field arithmetic. Checks passed: constant-on-nonzero quadratic-form nullities for f=1..8 (1,1, then all 0); tensor norm rank for 1..8 factors (exactly half dimension); minimum nontrivial Frobenius-orbit dimension for f=3..12 (2f); all 63 involutions of SL2(8) on its 252 C2-cosets (four nontrivial fixed labels each). These are auxiliary tests, not a library search or proof of Steinberg classification or #61.

Lean/Lake/Elan/GAP not available in the local environment; git ls-remote failed DNS (Could not resolve host: github.com). Repository cache, unit tests, and verify.py **not run**. No formal declaration, linked graph edge, selected route, Target or Result change. Independent review #5 required.

First unresolved mathematical goal: use the BAD order-four norm constraints to exclude the forced trivial composition factor in A=[K,H], or show A^b=(1+b)A despite such factors. In particular classify the indecomposable augmentation modules in the compressed exponent-four case and test the cyclic restriction obstruction for SL2(8). This is distinct from the nonabelian fixed-F4 class-two obstruction in #74.

Next commands from configured checkout:

    python3 Lucchini/Research/odd_degree_involution_check.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

For Lean formalization, start with the central quotient square-map argument or the norm-surjectivity under short exact sequences, independently of the representation-classification bridge. Do not close #1 or #3.
