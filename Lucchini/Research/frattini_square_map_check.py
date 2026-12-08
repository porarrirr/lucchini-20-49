from itertools import product
from math import prod


def gl_order(d):
    return prod(2**d - 2**i for i in range(d))


assert all(gl_order(d) % 5 for d in range(4))
assert gl_order(4) % 5 == 0

# UT_4(F2): an exponent-four, class-three kernel candidate type.
# Coordinates are entries (12,13,14,23,24,34).
def ut_mul(x, y):
    a,b,c,d,e,f = x
    A,B,C,D,E,F = y
    return (a^A, b^B^(a&D), c^C^(a&E)^(b&F),
            d^D, e^E^(d&F), f^F)


U = list(product(range(2), repeat=6))
one = (0,)*6
sq = {ut_mul(x,x) for x in U}
phi = {x for x in U if x[0] == x[3] == x[5] == 0}
closure = {one}
while True:
    new = closure | {ut_mul(a,b) for a in closure for b in sq}
    if new == closure:
        break
    closure = new
assert closure == phi
assert all(ut_mul(x,x) == one for x in phi)
assert any(ut_mul(x,y) != ut_mul(y,x) for x in U for y in phi)

# An extraspecial group of order 32, with central coordinates in F2.
# This checks the commutator duality used in the proof, not a search for G.
V = list(range(16))
E = list(product(V, range(2)))

def dot(x, y):
    return (x & y).bit_count() % 2


def cocycle(x, y):
    return dot(x & 3, y >> 2)


def mul(a, b):
    x,c = a
    y,d = b
    return (x^y, c^d^cocycle(x,y))


def comm_form(x,y):
    return cocycle(x,y)^cocycle(y,x)


characters = {tuple(dot(a,x) for x in V) for a in V}
inner_characters = {tuple(comm_form(a,x) for x in V) for a in V}
assert characters == inner_characters and len(characters) == 16
for a in V:
    def shear(g):
        x,c = g
        return x,c^dot(a,x)
    assert all(shear(mul(x,y)) == mul(shear(x),shear(y)) for x in E for y in E)
print('GL orders checked; UT4: 64 elements, Phi elementary noncentral of order 8;')
print('extraspecial order 32: all 16 central shears inner, 16384 products checked')
