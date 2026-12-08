# Preserving the maximum order through one monolith cycle

Mathematical research for [#3](https://github.com/porarrirr/lucchini-20-49/issues/3),
node `target`. Related: [#14](https://github.com/porarrirr/lucchini-20-49/pull/14),
[#21](https://github.com/porarrirr/lucchini-20-49/pull/21), and
[#26](https://github.com/porarrirr/lucchini-20-49/pull/26).
Paper proof candidate, not a solution of 20.49.

**Claim.** Let \(G\) be finite with unique minimal normal subgroup
\(N=S^m\) for nonabelian simple \(S\). Let \(\rho\) act on the factors of
\(N\), and \(C=\ker\rho\). Suppose there is a surjection
\(\pi:G\to W\rtimes H\) killing \(N\), where \(W\) is elementary abelian
of characteristic \(p\), with a decomposition of \(H\)-modules
\(W=W_1\oplus\cdots\oplus W_t\) into nonzero summands. Assume that
\(\pi(C)=W\). Suppose Sylow \(p\)-subgroups of the actual factor-stabilizer
outer image are abelian of generator rank at most \(r\).
Then some \(H\)-stable sum \(W_I=\bigoplus_{i\in I}W_i\) with
\(|I|\le r\) has
\[
 \exp\pi^{-1}(W_I\rtimes H)=\exp G.
\]
In particular if \(r<t\), \(G\) is not exponent-minimal. This covers
\(W=(\mathbf F_4^2)^2\), \(H=SL_2(4)\) and cyclic outer Sylow 2 when
the permutation kernel maps onto all of \(W\), with no bound on the
number of factors and no assumptions on the other Sylow subgroups.

**Proof, prime \(p\).** The centralizer of \(N\) meets \(N\) trivially
and is normal, so it is trivial by uniqueness of the monolith.
Conjugation embeds \(G\) into the automorphism wreath product, with \(N\)
the full inner base. Use bars for quotienting by \(N\).
Choose \(g\in G\) of order \(e_p(G)\), the \(p\)-part of \(\exp G\); such
an element exists by taking the primary component of an element that
attains the maximum \(p\)-part. In the wreath product, choose a cycle of
\(\rho(g)\) whose block restriction attains that order. Write \(\ell\) for
the cycle length and \(i\) for an anchor in the cycle. Then
\(\ell\operatorname{ord}((g^\ell)_i)=e_p(G)\): returning to the anchor
requires powers divisible by \(\ell\); on applying \(g^\ell\), all the
cycle's coordinate automorphisms are conjugate. The block orders are
\(p\)-powers and their lcm is their maximum.

Take a Sylow \(p\)-subgroup of \(\bar G\) containing \(\bar g\), and let
\(U\) be its intersection with \(\bar C\). Then \(U\) is Sylow in the
normal subgroup \(\bar C\), is normalized by \(\bar g\), and maps onto
\(W\). Since \(\bar C\) embeds in the outer-coordinate product, every
coordinate projection \(U_j\) lies in the actual outer image of the
respective factor stabilizer. Each is abelian of rank at most \(r\),
so \(U\) is also abelian. Denote the induced surjection by
\(f:U\to W\), and put \(K_0=\ker f\).

For \(u\in U\), \(\overline y=u\bar g\) is still a \(p\)-element with
the same permutation. At the chosen anchor the ordered outer return
of \(\overline y\) is
\(\lambda(u)(\bar g^\ell)_i\), where
\[
 \lambda(u)=\left(\prod_{j=0}^{\ell-1}\bar g^j u\bar g^{-j}\right)_i
 \quad\text{lies in }U_i.
\]
This is a homomorphism in \(u\) because the conjugates all lie in the
abelian \(U\). Crucially, the target is **one** coordinate projection,
not the product of the outer groups. The induced map
\(\lambda_*:W\twoheadrightarrow \lambda(U)/\lambda(K_0)\) has elementary
abelian image of dimension at most \(r\): the image of \(U\) in \(U_i\)
is a subgroup of an abelian \(p\)-group of rank at most \(r\), hence of
rank at most \(r\) itself (compare the ranks of their order-\(p\)
torsion), and the quotient cannot increase rank.

Write \(\pi(g)=(w,h)\). The images of the \(W_j\) span the target of
\(\lambda_*\), so choose at most \(r\) indices \(I\) whose images already
span (take a basis from the union of bases of these images). Pick
\(w'\in W_I\) with \(\lambda_*(w')=\lambda_*(w)\). Pick \(u\) with
\(f(u)=w'-w\); now \(\lambda(u)\in\lambda(K_0)\), so multiply \(u\) by
a suitable element of \(K_0\) to get \(\lambda(u)=1\) without changing
\(f(u)\). Thus \(\overline y\) has the original outer return at the
critical cycle, and \(\bar\pi(\overline y)=(w',h)\).

To lift \(\overline y\), start with any lift. Left multiplication by
an element of the full inner base supported at a chosen cycle anchor
changes that return by arbitrary left inner multiplication and does
not affect the other cycles. On the critical cycle prescribe exactly
\((g^\ell)_i\). On every other cycle choose a \(p\)-element return in
the prescribed outer coset: take the \(p\)-primary component of any
element of that coset, which leaves its image unchanged because the
outer return has \(p\)-power order (it is a coordinate of a power of
\(\overline y\)). All cycle lengths and return orders are now powers
of \(p\), so the lift is a \(p\)-element; its critical block has order
\(e_p(G)\). Inner adjustments lie in \(N\) and do not change its
image \((w',h)\).

**Primes \(q\ne p\).** Choose a \(q\)-element of order \(e_q(G)\).
Its image \((v,k)\) is a \(q\)-element, and \(k\) has the same order
\(n\) as the image since the cyclic subgroup meets \(W\) trivially.
The \(n\)-th power gives \(\sum_{j=0}^{n-1}k^jv=0\). Coprime averaging
on \(W\) gives \(\ker(\sum k^j)=\operatorname{im}(1-k)\) (the averaging
projection onto \(W^k\)), so \((v,k)\) is conjugate into \(H\) by a
translation in \(W\). Lift this conjugation to \(G\). The resulting
\(q\)-witness lies in \(\pi^{-1}(H)\), which is contained in the
same subgroup chosen for \(p\). Hence that subgroup has full exponent.

**Checks and exact remaining obligation.** The finite support check
exhausts all cyclic and rank-two linear return maps from
\((\mathbf Z/4)^3\), with quotient \(W=(\mathbf F_2)^3\) split into
three coordinate lines: 266,240 comparisons, including 51,264
rank-two cases where fewer than two summands fail. It verifies exact
return equality rather than an order-only inequality. These checks
do not replace the group argument. The \(\pi(C)=W\) hypothesis is
essential to this argument. When \(\pi(C)\) is a proper submodule, the
available translations for a fixed factor permutation form only an
affine coset of \(\pi(C)\), and the chosen \(W_I\) may miss it. First
remaining obligation: for the two-copy crown with \(\pi(C)\cong V\),
determine when the affine fiber of the critical return meets a
proper \(H\)-submodule of \(W\); do not assume generic rank-one
translates meet the fiber.

Replay: `node Lucchini/Research/monolith_single_cycle_compression.js`
(executed in V8, CLI replay not run), followed by
`lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py`.
Lean 4.36 and repository verifier not run; independent review
needed. Target, Result, and proof graph unchanged.
