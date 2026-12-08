# Literature and starting points

- A. Lucchini, [The Kourovka Notebook, Problem 20.49](https://arxiv.org/abs/1401.0300v50). Compare the precise question and the note on soluble groups with the [pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Kourovka/20_49.lean).
- E. Detomi and A. Lucchini, *Probabilistic generation of finite groups with a unique minimal normal subgroup*, J. London Math. Soc. (2), 87(3), 689–706 (2013). The upstream formalization cites this for the three-generator variant. Identify the exact theorem and hypotheses before using it as a reduction.
- Mathlib entry points include `Mathlib.GroupTheory.Exponent`, `Mathlib.GroupTheory.Solvable` and the subgroup and quotient-group APIs. Record the precise declaration and any missing bridge when translating a paper.
