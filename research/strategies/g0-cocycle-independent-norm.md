# G0 fourth-power replay without cocycle bilinearity

Refs #5, #152, #153, #154, #155, #156. This is a fallback for the BAD lift
obligation in #149. It does not certify the pinned export in Lean by itself.

## Claim

Let K=A×Z have the normalized binary cocycle product, where A and Z are
elementary abelian 2-groups (not necessarily bases of a split group).
For each vertex p let phi_p:K→K be a homomorphism that fixes parity A.
Use the left-wreath convention of #154. Write a lift as phi(x)t, with
permutation tau and packet f_p for t. At p_i=tau^i p the i-th packet is
phi_{p_{i+1}}(x) f_{p_i}; multiply in order 3,2,1,0.

* On a 2-orbit, the fourfold product is the square of a product of two
  packets. Its parity is the sum of the two unshifted parities: each
  phi adds the same parity, which cancels. For every y=(a,u), y²=(0,c(a,a)),
  so the square only depends on parity. Thus the fourfold product equals
  that at x=1 on this orbit, without assuming bilinearity.
* On a 4-orbit, write x=(a,0)(0,z) and C_p(z)=center(phi_p(0,z)).
  Each C_p is additive: phi_p is multiplicative and its two images of
  zero parity multiply by simple addition. Replacing x=(a,0) by (a,z)
  shifts the fourfold product by the central packet with value
  C_{p_1}(z)+C_{p_2}(z)+C_{p_3}(z)+C_{p_0}(z). Thus check the eight
  direct parity evaluations and 35 zero-center-sum basis equations at
  one vertex per 4-orbit. Rotating a product conjugates it; being 1
  propagates to all four vertices. Do not claim the packed values agree
  on arbitrary starts if they are nonidentity.
* With #152's six BAD involution reps and fifteen BAD order-four reps:
  46,080 direct paired-square identity checks on 2-orbits; 57,600 × 8
  direct checks and 57,600 × 35 center coefficients on 4-orbits.
  The extra four rows per orbit relative to #156 avoid any cocycle
  bilinearity premise or mixed-term identity. Identity quotient elements
  are handled separately by exponent-dividing-four of K.

## Validation

V8 exact test on a 3+2 bit noncommutative group with a genuinely
nonbilinear cocycle (168 failed left-additivity equations, all 512 cocycle
equations true): 131,072 period-two comparisons; 32,768 four-product
center-shift comparisons, 24,576 with nonzero correction. Reproduce with
`node Lucchini/Research/g0_nonbilinear_norm_test.js`.

Lean 4.36 and the pinned export were **not run in this PR**. The Lean file
depends on #154's `BinaryCocycleGroup` module, not on main alone.
Next: overlay this branch's new files onto #155 or a descendant of #154,
run `lake env lean Lucchini/Research/G0CocycleIndependentNorm.lean`,
then connect the local product identities to the packed arrays. The
first missing end-to-end goal is the 43 packed zero checks at each
order-four representative orbit, plus the direct squares for order two.
Unchanged: Target, Result, verifier, proof graph, and route selection.
