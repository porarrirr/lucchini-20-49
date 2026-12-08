# Direct fixed-exponent 240 lift from the portable crown separator

Refs #1, #3, #5, #18, #74, #93, #96, #131; graph node target, exploration.
Primary role: mathematical research. This is a direct finite group construction,
not an application of #74's lattice/nesting lemma. The full #93 certificate
is an explicit input obligation; no unconditional independent crown decision
or Lean proof is claimed here.

## 1. Exact finite group and relation separator

Let F be the free group on x,y,z with the #93 marking onto Q; R is its
free kernel, rank 30721. The good/bad sets are exactly those in #18.
Write S={w^4 : w in F, rho(w) forbidden}, T=x^4, all in R. The exact
fixed-exponent relation subgroup in R/gamma_3(R) is
D=<s^2 : s in S>. The identity is forbidden, so D contains all eighth
powers. S is F-conjugacy-invariant; D is F-normal. The question is whether
T^2 belongs to D. There is no sampling approximation in this definition.

Take the binary separator phi:R -> H2 supplied by #93, with
H2=F2^d x F2 (d=173) and multiplication
(v,z)(w,t)=(v+w,z+t+omega(v,w)), omega bilinear.
Assume exactly the two obligations:

(A) phi(s)=1 for **every** s in S (not only the frame or a sample);
(B) phi(T)=(0,1).

The reported complete #93 normal-core replay implies (A) and (B).
Condition (A) is also enough for all conjugates, because S is
F-conjugacy-invariant.

Define Omega:(Z/4)^d x (Z/4)^d -> Z/4 by lifting the entries of
omega's matrix to 0 or 1 (not by lifting its evaluated bit).
Use H4=(Z/4)^d x Z/4 with multiplication
(a,c)(b,e)=(a+b,c+e+Omega(a,b)).
Bilinearity gives associativity, identity (0,0), inverse
(-a,-c+Omega(a,a)), central commutators, and power formula
(a,c)^n=(na,nc+binom(n,2)Omega(a,a)). Thus H4 is a finite class-at-most-two
2-group, exponent dividing 8. Reduction mod 2 is a surjective
homomorphism H4 -> H2.

Choose each original Schreier generator's H4 image to be the
coordinatewise 0/1 lift of its H2 image. Since R is free this defines
a homomorphism psi:R -> H4, reducing to phi. There is no claim that
the 0/1 section of H2 itself is a homomorphism.

For s in S, (A) implies psi(s)=(2a,2c), hence psi(s)^2=(0,0).
For T, (B) implies psi(T)=(2a,2c+1), hence psi(T)^2=(0,2).
Therefore psi(D)=1 while psi(T^2) != 1. This is a separating
certificate for the exact exponent-240 relation subgroup, not a
necessary-condition survivor. It does not require the rank of D,
the doubled-log span formula, or the nesting/scaling theorem #74.

The certificate is compact: #93's binary form and original Schreier
generator images, the 0/1 lift rule, and proof of (A). It suffices
even if psi is not F-equivariant. Do not assert that psi alone
descends to a quotient of F.

## 2. Actual finite selective extension, including normalized free product

Let N=intersection_{f in F} ker(psi precomposed with conjugation by f).
Because ker psi is normal in R, at most |Q|=15360 conjugate
kernels occur. N is F-normal and contained in R. The kernel K=R/N
embeds in a finite direct product of at most 15360 copies of H4,
so is finite, class at most two, exponent dividing 8. Explicit
crude bound |K|<=2^(348*15360); no minimality or exact order asserted.
Each s^2 in D vanishes under every conjugate by (A), so D is killed.
T^2 survives in the identity conjugate. Hence G=F/N is an explicit
finite extension of Q with x^8!=1 and x^16=1. Every lift of every
forbidden q has eighth power 1. Every 2-element projecting to a good
q has sixteenth power 1; every other 2-element has eighth power 1.
The odd parts of exp(G) are exactly 3 and 5 since K is a 2-group and
Q has odd parts 3 and 5. Therefore exp(G)=240.

The #93 free-three marking and #18 normalized free-product marking
must not be silently identified. In G, y^3 and z^5 lie in K;
so y^24=z^40=1. Put y0=y^16 and z0=z^16. They have orders 3 and 5
and the same images in Q as y,z (16 is 1 modulo both 3 and 5).
The subgroup G0=<x,y0,z0> still maps onto Q with class-two 2-kernel,
same exponent and witness condition. Consequently the marked
normalized cover Z*C3*C5 maps onto G0, and its exact exponent-240
relation subgroup likewise fails to contain x^8. This handles the
marking discrepancy without requiring the original map on R to kill
y^3 and z^5. No dependence on #74's all-exponent reduction.

The crown obstruction from #18/#93 then shows, at paper level,
that no two-generated subgroup of G0 has exponent 240:
a full-exponent subgroup has 3- and 5-witnesses projecting to
SL2(4), hence surjects onto SL2(4), and a good translation from its
16-witness forces both natural-module copies into its image in Q.
But Q cannot be two-generated. That implication still requires
independent review and formal integration.

## 3. Independent verification of the input obligation and current limits

Read #93's portable data at immutable commit
afc05a679facc943f224a23921c60b7a416f6ddb. Blob IDs:
sample.dual.gz daaf7fceb5378a8168fbed66d2a520e2860b31c7;
frame.jsonl.gz 65ee14d5c6cc0471bf5bb993089f5215453d8675.

In this session an independent V8 implementation decoded the actual
gzip inputs (checking CRC and length), rebuilt the BFS Cayley graph and
signed chord marking, and obtained:
* |Q|=15360, Schreier rank 30721, d=173;
* all 3916 forbidden tree-lift fourth powers evaluated to (0,0)
  in the original scalar separator;
* all 30548 frame words had forbidden image and their fourth powers
  evaluated to (0,0) in that separator;
* x^4 evaluated to (0,1).

The frame rank and the other 65 normalized orbit maps were **not**
independently replayed in this session. The source of #93's complete
verifier was inspected: given a verified invariant parity projection,
normalization of the conjugate scalar map differs only by a function
of projected parity; on the zero parity fiber the normalized
signature is a linear scalar test. Its orbit span is therefore closed
by expanding independent signatures, provided the equivariance and
closure checks succeed. Killing a full independent frame in all maps
reduces generation of the quotient by the normal core to the retained
parity basis (Frattini theorem). For a forbidden tree lift t,
(r t)^4 is a product of four conjugates of r followed by t^4.
In a class-two group the multiplicative defect of that norm is a
product of pairwise commutators, bilinear on the binary parity
coordinates; checking every ordered generator pair and every single
generator suffices. This justifies the type of #93 check, rather than
assuming that a root-only replay implies (A). Full numerical replay
remains an independent obligation.

The submitted Python checker reproduces the root checks and verifies
the actual eighth power by the genuine integral bilinear group law.
The local Python self-test passed 20,000 exact group-law controls
(associativity, inverses, exponent, both possible lifted squares).
Local reconstruction also confirmed x^2 is Schreier chord 1,
so (B) gives psi(x^8)=(0,2) directly from the power formula.
The local Python root replay with the actual compressed data was not
run: data available through the GitHub connector but not the local
container. The V8 root replay was independently executed. No exact
full relation matrix rank is claimed; a valid separator is sufficient
for exact nonmembership once (A) has been replayed.

## 4. Reproduction / handoff

Obtain the two compressed inputs and #93 verifier sources at the
immutable ref above. Do not run Python with -O. From this branch:

    python3 Lucchini/Research/agent05_exp240_lift.py --self-test
    python3 Lucchini/Research/agent05_exp240_lift.py /path/sample.dual.gz /path/frame.jsonl.gz

From a separate checkout of the pinned #93 ref:

    folder=research/certificates/crown-exp120-v1
    work=$(mktemp -d)
    gzip -dc "$folder/sample.dual.gz" > "$work/sample.dual"
    python3 Lucchini/Research/verify_crown_dual_extension.py "$work/sample.dual" --signature-orbit "$work/orbit-basis.txt"
    python3 Lucchini/Research/check_crown_dual_core.py "$work/sample.dual" "$folder/frame.jsonl.gz" "$work/orbit-basis.txt" --frame-file
    python3 Lucchini/Research/verify_crown_obstruction.py

Required expected complete result: 66 orbit maps; 239778 norms;
41481594 mixed checks. Then the direct H4 lift above proves the
fixed exponent-240 nonmembership, independent of #74.
Formal proof obligations: bilinear mod-4 group law and square lemma;
free Schreier lift; F-normal core; exact #93 finite coverage and
crown obstruction. First next action: independent complete #93 replay,
then formalize these direct lift lemmas. No GAP search.

Lean/Lake/Elan not installed locally; git ls-remote failed with
"Could not resolve host: github.com". Repository cache, unittest and
verify.py NOT RUN. On configured Lean/Mathlib v4.36.0 checkout run:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Draft pending independent #5 review. No Target, Result, proof graph,
STATUS, toolchain, verifier or selected route change. Do not close
#1/#3 or claim a Lean-verified counterexample.
