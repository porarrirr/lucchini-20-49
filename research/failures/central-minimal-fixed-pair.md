# Fixed exponent-realizing quotient pairs need not lift

Affected: target node, [#2](https://github.com/porarrirr/lucchini-20-49/issues/2), [#3](https://github.com/porarrirr/lucchini-20-49/issues/3).

**Refuted auxiliary claim:** For every finite G, normal N, and pair a,b in G/N with e(⟨a,b⟩)=e(G/N), there exist lifts x,y with e(⟨x,y⟩)=e(G). This is false even when N is central minimal normal and a,b are linearly independent in an elementary abelian quotient.

Use additive notation. Take G=C4×C2×C2, N=⟨(2,0,0)⟩. Then Q=C2³ with quotient map π(i,j,k)=(i mod 2,j,k). Put a=(0,1,0), b=(0,0,1) in Q. They generate an order-4 subgroup of exponent 2, equal to e(Q). Any lifts have even first coordinate, so their subgroup lies in 2C4×C2×C2, of exponent 2. But e(G)=4. N has order 2 and is central, hence minimal normal.

This is not a counterexample to 20.49 itself: (1,0,0) has order 4 and generates a subgroup of exponent 4.

## Reproduction

The following exhaustive check of the four ordered lifts of this single prescribed quotient pair was run with Python 3.13.5; no GAP/SmallGroups search was performed.

```python
from itertools import product
from math import lcm
G = list(product(range(4), range(2), range(2)))
def pi(x):
    return (x[0] % 2, x[1], x[2])
def add(x, y):
    return tuple((a+b) % m for a,b,m in zip(x,y,(4,2,2)))
def order(x):
    y = x
    n = 1
    while y != (0,0,0):
        y = add(y,x)
        n += 1
    return n
def subgroup(x,y):
    H = {(0,0,0)}
    todo = list(H)
    while todo:
        z = todo.pop()
        for w in (x,y):
            t = add(z,w)
            if t not in H:
                H.add(t)
                todo.append(t)
    return H
A = [x for x in G if pi(x) == (0,1,0)]
B = [x for x in G if pi(x) == (0,0,1)]
print(lcm(*map(order,G)))
print([lcm(*map(order,subgroup(x,y))) for x in A for y in B])
```

Output (equivalent to the labeled local run):

```
4
[2, 2, 2, 2]
```

The issue is failure of the exponent of the full inverse image, not the choice of individual lifts. For a central kernel, that condition is exactly the obstruction; see [the positive lifting criterion](../strategies/central-hall-lifting.md).
