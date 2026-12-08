# Rank-one bounds in the crown base do not suffice

Issue #3 / #1. A scoped obstruction to the route in research/strategies/abelian-2-kernel-top-square.md. Not a counterexample to Lucchini 20.49.

## Exact rejected auxiliary claim

In characteristic two, let D=F_4, H=SL_2(D), V=D^2 and W=V direct sum V. Suppose a finite group P with an H-action has an H-equivariant quotient P -> W with abelian kernel K of exponent 4, and every lift of a rank-deficient tuple in W has order at most 4. These conditions alone do NOT force exp(P)<=4, even if the action of W on 2K is trivial and the maximal-order square map has determinant form.

## Explicit algebra group

Let T be the positive-degree tensor algebra over D on W, with four generators A,B,C,D0 in degree one corresponding to (e1,0),(e2,0),(0,e1),(0,e2). Define a linear functional on degree four by

    ell(w1 tensor w2 tensor w3 tensor w4)
       = det(first(w1), second(w2)) det(first(w3), second(w4)).

Let I consist of ker ell in degree four and all terms of degree >=5. This is a two-sided ideal because multiplication by positive degrees raises degree. Put J=T/I. Its graded dimensions over F_4 are 4,16,64,1, so it is finite and J^5=0. The functional ell is SL_2(D)-invariant and is invariant under exchanging the first two with the last two slots. Thus H acts by algebra automorphisms, and elements of J^2 commute: only degree-two times degree-two can contribute, and ell has this block symmetry.

The algebra group P=1+J has order 4^85, with multiplication (1+x)(1+y)=1+x+y+xy and inverses given by the finite geometric series. The kernel K=1+J^2 of P->W is abelian of exponent 4: all its elements have fourth power 1, and (1+A D0)^2=1+z where z is the nonzero degree-four basis element. The fourth power of 1+x in characteristic two is 1+x^4. If w=(v_1,v_2) is the degree-one part of x, all terms involving higher degrees disappear, and

    x^4=ell(w tensor w tensor w tensor w) z
       = det(v_1,v_2)^2 z.

Thus every lift of a rank-deficient w has order <=4, and every lift of a full-rank w has order 8. Moreover 2K (multiplicatively the square subgroup) is 1+D z, central in P. Every scalar in it occurs as a commutator of 1+A with 1+lambda D0 A D0, the second factor being in K[2], because ell(A D0 A D0)=1 but ell(D0 A D0 A)=0. Hence the necessary intersection [W,K[2]] cap 2K from the companion note can be nonzero, indeed equals 2K. The local conditions cannot by themselves rule out these kernels.

## Why this does not refute the target

Extend to G=P semidirect H with quotient Q=W semidirect H. Let h be the transvection e1->e1, e2->e1+e2. In G,

    ((1+B),h)^2 = (1+B)(1+A+B) = 1+v,
    v=A+B A+B B.

The degree-one part A is nonzero rank one. Its square has nonzero degree-two term A A, so 1+v has order exactly 4, and ((1+B),h) has order 8. This witness belongs to the preimage of the first-coordinate subgroup V semidirect H, a proper subgroup. In fact exp G=120: H has order 60 and element orders 1,2,3,5; the odd prime parts are 3 and 5; for any 2-element projecting onto an involution h', its square has degree-one part (1+h')w of rank at most one, so its order is at most 8. Elements of P have order at most 8 as well. The proper preimage realizes 8,3,5, hence the full exponent. Consequently G is not exponent-minimal. The auxiliary local construction fails precisely on the additional witness condition for nontrivial H-components. It is not evidence of a counterexample to 20.49.

## Reproduction

Run python3 Lucchini/Research/crown_square_model.py (Python 3.13.5, no dependencies). Exact arithmetic over F_4, not GAP and not a group-library search. It checks all 256 degree-one tuples (76 rank deficient, 180 full rank), all 256 ordered products of degree-two basis words for commutation, the three nonzero scalar commutators, and the transvection witness. Higher-degree terms cannot affect fourth powers by the grading, as proved above. Local output:

    GF(4) rank-deficient/full-rank vectors: [76, 180]
    All 256 degree-2 basis product commutations checked.
    Top layer nontrivial commutators checked for all nonzero GF(4) scalars.
    One-coordinate transvection lift has order 8; not a counterexample.

The first unresolved obligation is to exploit the universal bound on 2-elements with nontrivial H-component, not just rank-deficient vectors of W. No Lean proof or group-library exhaustiveness asserted.
