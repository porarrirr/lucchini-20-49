# Affine fourth powers for the compact G0 certificate

For [#5](https://github.com/porarrirr/lucchini-20-49/issues/5), graph
node target. Refines the BAD lifting step of [#152](https://github.com/porarrirr/lucchini-20-49/pull/152)
for the exact [#153](https://github.com/porarrirr/lucchini-20-49/pull/153)
data. Intended to consume the coordinate homomorphisms of
[#155](https://github.com/porarrirr/lucchini-20-49/pull/155), not to
reprove them. This is a paper reduction plus an executable comparator,
not a Lean proof.

Write kernel coordinates as \((a,u)\in V\times Z\), with \(V=\mathbf F_2^3\),
\(Z=\mathbf F_2^{35}\), law
\[
 (a,u)(b,v)=(a+b,u+v+c(a,b)).
\]
Require a bilinear \(c\). This is a finite, independently checkable
hypothesis (two sets of \(8^3\) equations), not a consequence of
associativity alone. Let the embedded kernel have coordinate maps
\(\phi_p(a,u)=(a,T_p(a)+C_p(u))\), with \(T_p,C_p\) linear; these are
the parity-fixing maps of the #155 construction, and the subgroup
and lifting prerequisites still have to be discharged.

Let a BAD representative lift \(t\) have permutation \(\tau\) of order
2 or 4 acting on the quotient vertices by left multiplication, and
coordinate array \(f\). Let \(p_i=\tau^i p_0\) with \(0\le i\le4\),
and put \(d_i=\operatorname{low}(f(p_i))\), \(D=d_1+d_3\).
In the coordinate convention of #149 and #154,
\[
 (\phi(a,u)t)^4(p_0)=t^4(p_0)\,
  \Big(0,\ \sum_{i=1}^4[T_{p_i}(a)+C_{p_i}(u)]+c(a,D)+c(D,a)\Big).
\]
Here each product on the right is a product in the coordinate group,
and the second term is central.

**Proof.** At \(p_i\) the coordinate of \(\phi(a,u)t\) is
\(\phi_{p_{i+1}}(a,u)f(p_i)\), and its fourth product is ordered
\(i=3,2,1,0\). Each low coordinate has changed from \(d_i\) to
\(d_i+a\), so the total low part is unchanged. The individual
high parts change by \(T_{p_{i+1}}(a)+C_{p_{i+1}}(u)+c(a,d_i)\).
In the collection term \(\sum_{i>j}c(d_i+a,d_j+a)\), the six copies
of \(c(a,a)\) cancel. The multiplicity of \(c(d_i,a)\) is \(i\),
and that of \(c(a,d_j)\), including the individual high changes,
is \(1+(3-j)=4-j\). In binary characteristic both contributions
are precisely the two cross terms with \(D\). This proves the formula.

**What can be omitted.** For a BAD involution (order-two permutation),
\(p_{i+2}=p_i\), so the four linear terms cancel in pairs and \(D=0\).
Thus *every* lift in that coset has the same fourth power as \(t\);
only the constant needs checking. For the order-four classes the
displayed correction is linear in \((a,u)\), hence only the three
parity generators and 35 central basis vectors need coefficient
checks. Ordered cross-pair tests are unnecessary under the stated
hypotheses. One point per orbit suffices for both cases: when
\(\tau^4=1\), the four-factor return products at consecutive vertices
are related by cyclic rotation and are conjugate, so identity of
one forces identity at all vertices. This last argument is about
the **identity predicate**, not equality of arbitrary coordinate
values across the orbit.

The formula gives the following small checker interface:
- involutions: one constant per orbit, \(6\cdot7680=46080\);
- order four: one constant plus 38 coefficients per orbit,
  \(15\cdot3840\cdot39=2246400\).
An exponent-eight witness and the 48 relator memberships remain
separate. No assertion about normalization or all-lift coverage follows
until the coordinate maps are connected to the actual embedded subgroup.

**Verification and replay.** The synthetic test compares the formula
to direct multiplication in 16,384 cases with noncommutative bilinear
cocycle, including 6,144 nonzero corrections. The period-two cases
all cancel, and a separate control exhibits a nonvanishing cross
term. Executed in V8. The extra comparator reads the pinned #153
payload via the decoder and quotient builder from #152 (head
40abaabb248dcfd1489e0be0259623c6333a246e or the two earlier source
files at b9285f9af4fad8a7c73d6372d3742aff46efc023). Commands:

    node Lucchini/Research/g0_affine_fourth_audit.js --self-test
    node Lucchini/Research/g0_affine_fourth_audit.js /tmp/g0.bin /path/to/pr152/Lucchini/Research

The second command also compares the closed formula to a direct
product at eight mixed elements for every orbit, rather than assuming
the index orientation. This revision has not run the comparator on
the actual export; no real-data coverage or Lean proof is claimed here.
The full independent direct replay in #152 is a separate result.
Next: discharge bilinearity and the central-column equations using
kernel-checked chunks tied to the fixed payload, then apply the
formula to the actual embedded subgroup. Lean 4.36 and repository
verifier not run. Target, Result, graph and route unchanged.
