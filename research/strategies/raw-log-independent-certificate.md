# Independent raw-word certificates and a scalar lift from exponent 120 to 240

Refs #3, #1, #18, #74, #93, #96, #123, #124, #125, #126; graph node target (exploration). Primary role: integration and verification. Paper proof candidate, exact small regressions, Lean candidate **not run**. No claim that the full crown certificate has been re-run here.

## 1. Exact uncompressed criterion

Use the free-three-generator marking from #93 (NOT the different ordering in #96). Let F be free on the marked triple, R=ker(F->Q), L=R/gamma_3(R), A=Z^n its abelianization and C=exterior^2 A. n=30721. Let S consist of the images of w^4 for *every* ambient word whose image is a forbidden 2-element, including identity. This is conjugation-invariant in F, hence in L, and contains all fourth powers of L. Let t be the image of the distinguished translation lift x^4. Use the doubled logarithm lambda with lambda(x_i)=(e_i,0), lambda(uv)=lambda(u)+lambda(v)+(0,a_u wedge a_v), lambda(u^k)=k lambda(u). Thus the integral lattice J=span_Z lambda(S) contains 4(A+C): use x_i^4 and (x_i x_j)^4, subtracting the two pure powers. Work modulo four.

For completeness, t^2 belongs to D_2=<s^2:s in S> iff lambda(t) belongs to J. In the forward direction collect a product of squares (allow inverses): dividing its doubled logarithm by two gives sum lambda(s_i) plus 2 sum a_i wedge a_j. The latter belongs to J since lambda(r s r^-1)-lambda(s)=(0,2a_r wedge a_s). Conversely an integral combination for lambda(t) gives a product of squares with central log discrepancy 4 sum a_i wedge a_j. Each such term is the doubled log of a commutator [s_i^2,s_j] (up to convention sign) in D_2 by normality. Correct the discrepancy, then injectivity of the rational class-two logarithm gives equality. This is a direct verification of the exact test of #74, not an inference from a compressed rank.

Positive certificate: give a finite list [coefficient,start,ambient_word], with coefficient 1,2,3 modulo 4. The verifier reconstructs Q and its rooted Cayley tree, checks the forbidden condition at the root, walks the fourth power from start, and reads the signed non-tree edges in order. This is a genuine conjugate by a tree path, not just a transfer row. It computes lambda modulo four in the original basis and subtracts the specified combination from lambda(t). An identically zero residual is a sufficient proof of membership (no exhaustiveness required). No Gaussian elimination or compressed coordinate map is trusted. Do NOT square a product of forbidden fourth powers in lieu of individual powers.

## 2. New direct lift of a scalar group separator

Suppose the independently replayable data of #93 provide f:L->H where H consists of (v,z) in F2^d x F2 with multiplication (v,z)(w,u)=(v+w,z+u+omega(v,w)), omega bilinear. Write f(x_i)=(v_i,z_i), using binary representatives. Let Omega be any integral bilinear lift of omega (e.g. its 0/1 coefficient matrix) and P:A->Z^d send e_i to v_i. For a word w let f(w)=(v(w),z(w)) and a(w) its integral abelianization. Then v(w)=P a(w) mod 2.

Define a Z/4-linear functional chi on (A+C)/4 by its original basis coefficients:

    chi(e_i) = 2 z_i - Omega(v_i,v_i) mod 4
    chi(e_i wedge e_j) = Omega(v_i,v_j) - Omega(v_j,v_i) mod 4   (i<j).

The exact identity is

    chi(lambda(w)) = 2 z(w) - Omega(P a(w), P a(w)) mod 4.    (*)

Here z(w) on the right is the integer 0 or 1, not a chosen linear lift of a group character. Proof: (*) holds for generators. For u,w the change of the RHS from the sum of its values on u and w is

    2 Omega(Pa(u),Pa(w))
      - Omega(Pa(u),Pa(w)) - Omega(Pa(w),Pa(u))
    = Omega(Pa(u),Pa(w)) - Omega(Pa(w),Pa(u)) mod 4.

The first equality uses the group law and reduction mod 2 of the projected abelian coordinates. This is exactly chi applied to the wedge term in lambda(uw). Both sides are zero at the identity, and the wedge of a vector with its negative is zero, so the same identity follows for inverse generators and by word induction. No choice of Gaussian pivots or parity quotient is needed.

If f(s)=(0,0), then Pa(s) is even coordinatewise and (*) is zero mod 4. If f(t)=(0,1), then (*) equals 2. Consequently, **if f kills all original forbidden powers, chi annihilates their full original log lattice and separates t**, proving t^2 notin D_2 directly, without running exponent-240 elimination or assuming #74's nesting lemma. Even the noninvariance of f under F-conjugation is harmless if the hypothesis covers every conjugate; vanishing only on a restricted set is insufficient. A second alternative certificate for t with nonzero image parity is any binary linear functional on v that separates the target, lifted by multiplying its values by 2.

This yields the following conditional handoff: the full normal-core certificate claimed in #93, if independently validated with its universal coverage proof, already gives an explicit exponent-240 separating character via (*). It is not necessary to materialize n(n-1)/2 entries. Conversely a verified positive membership certificate for exponent 240 contradicts any proposed global exponent-120 separator with these hypotheses. This cross-check does not require trusting the augmented compression of #96 or #123-125.

## 3. Independent checker and certificate formats

The standalone Node script crown_raw_log_certificate.js uses only the Node standard library and does not import search code. It reconstructs the GF(4) group and the #93 BFS/chord marking independently. The translation columns are packed in order, and matrix multiplication is row-major, matching #93. The target is always regenerated from the distinguished generator 1; certificate input cannot redefine it. All ambient letters, start indices, coefficients and forbidden projections are checked. The positive checker is deliberately uncompressed; a dense raw residual may exhaust resources. It fails rather than report membership in that case.

    node Lucchini/Research/crown_raw_log_certificate.js --self-test
    node Lucchini/Research/crown_raw_log_certificate.js --member /tmp/member.jsonl
    node Lucchini/Research/crown_raw_log_certificate.js --restricted-separator /tmp/words.jsonl /tmp/sample.dual

The first format is one JSON array [coefficient,start,word] per line. The second is the #93 [start,word] JSONL and crown-central-dual-v1 file. In both, word is a signed one-based ambient generator list; start is the zero-based BFS vertex of the same marked graph. The second command's SUCCESS is an actual membership check in the raw log lattice of genuine forbidden factors. The third command deliberately reports **restricted** verification only; it does not verify the full normal-core orbit closure or basis/pair exhaustiveness. It checks both the group values and the lifted scalar, computing the latter by (*) with two bit planes for the integral vector modulo four, not by trusting a compressed search row. Malformed certificate or nonzero residual causes nonzero exit. For global nonmembership, independently replay #93's entire normal-core coverage, including all conjugate maps and the constant/single/pair argument, using the identical dual and marking; only then does (*) apply to all of S. An independent reviewer must verify the precise scope of #93's normal-core theorem and of #18/#74.

The positive certificate is constructive (original integral relation combination, with omitted multiples of four justified by the explicit fourth powers above). The negative certificate is a succinct original-lattice character, not a rank report. Both can be produced by any solver.

## 4. Regression evidence and remaining work

Exact tests executed in the tool's V8 JavaScript runtime (Node CLI itself not executed). Seed 2049: 300 independent random bilinear models, 100 signed words each, rank/dimension 1..7. Compared direct group evaluation and formula (*) with a separate uncompressed doubled-log collector and dot product on the original coordinates: 30,000 matches, including 18,402 identity images and 4,574 nonidentity central images. Explicit D8 commutator separation, cancellation modulo four, and rejection of the distinguished good translation as BAD passed. Crown reconstruction: order 15360, 30721 chords, 180 good translations, target two signed chords. These tests are NOT the actual large global certificate replay. No new numerical decision of the full crown was made.

Lean candidate RawLogCertificate.lean states the scalar product identity, even quadratic term, additive subgroup separation and finite sum soundness; it does not yet formalize the free-group logarithm or the global coverage of the dual. Lean/Lake/Elan absent; direct git ls-remote failed DNS (Could not resolve host: github.com); GitHub connector used for submission. Cache, repository unit tests, verifier, full CLI and full #93 replay **not run**. No formal graph entry. No Target/Result/active_route/graph/STATUS/verifier or toolchain changes. Independent #5 review required.

First unresolved goal: check the entire #93 certificate at its immutable head, then run the restricted raw replay on its frame as a cross-check (frame alone is not global). Compare the #93 marking and serialized image order exactly. Extract actual positive certificates from a solver if needed; none is asserted here. For a Lean proof, bridge the group law and original basis definition of lambda to lift_product via word induction, then formalize the normal-core finite coverage and use not_mem_of_separator. Reproduce on a configured checkout:

    node Lucchini/Research/crown_raw_log_certificate.js --self-test
    lake exe cache get
    lake env lean Lucchini/Research/RawLogCertificate.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

On the #93 checkout follow research/certificates/crown-exp120-v1/README.md for the actual full normal-core replay. No issue closed, no final proof or refutation claimed.
