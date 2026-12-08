"""Rebuild the marked SL2(F4) crown independently of search sources."""
import argparse
import itertools
import json
from functools import lru_cache
from agent03_certificate import Cover, need, verify
from agent03_dual_certificate import check


@lru_cache(None)
def fmul(a, b):
    # Polynomial multiplication modulo X^2+X+1, no lookup imported.
    x = 0
    for i in range(2):
        if b >> i & 1:
            x ^= a << i
    return x ^ (7 if x & 4 else 0)


@lru_cache(None)
def mm(a, b):
    return tuple(fmul(a[2*i], b[j]) ^ fmul(a[2*i+1], b[2+j])
                 for i in range(2) for j in range(2))


def det(a):
    return fmul(a[0], a[3]) ^ fmul(a[1], a[2])


I, Z = (1, 0, 0, 1), (0, 0, 0, 0)
E = (I, Z)


def mul(a, b):
    h, w = a
    k, v = b
    return mm(h, k), tuple(x ^ y for x, y in zip(w, mm(h, v)))


def power(a, n):
    x = E
    for _ in range(n):
        x = mul(x, a)
    return x


def orbit(gens, identity, multiply):
    order, seen = [identity], {identity}
    for x in order:
        for g in gens:
            y = multiply(x, g)
            if y not in seen:
                seen.add(y)
                order.append(y)
    return order


def marking(profile):
    matrices = list(itertools.product(range(4), repeat=4))
    H = [I] + [h for h in matrices if h != I and det(h) == 1]
    need(len(H) == 60, "SL2(4) count")
    if profile == "93":
        generators = [(I, I), ((0, 1, 1, 1), Z), ((0, 1, 1, 2), Z)]
        vertices = orbit(generators, E, mul)
        target = [1]*4
    else:
        need(profile == "96", "unknown marking profile")
        h3, h5 = next((a, b) for a in H[1:] if power((a, Z), 3) == E
                      for b in H[1:] if power((b, Z), 5) == E
                      and len(orbit([a, b], I, mm)) == 60)
        generators = [(h3, Z), (h5, Z), (I, I)]
        # #96 uses fixed H index and column-major translation digits.
        translations = [tuple((w >> (2*j)) & 3 for j in (0, 2, 1, 3)) for w in range(256)]
        vertices = [(h, w) for h in H for w in translations]
        target = [3]*4
    need(len(vertices) == 15360 and vertices[0] == E, "crown order/identity")
    index = {q: i for i, q in enumerate(vertices)}
    right = [[index[mul(q, g)] for g in generators] for q in vertices]
    forbidden = [i for i, q in enumerate(vertices) if power(q, 4) == E
                 and not (q[0] == I and det(q[1]) != 0)]
    need(len(forbidden) == 3916, "forbidden crown count")
    cover = Cover(right)
    need(len(cover.edges) == 30721 and len(list(cover.representatives(set(forbidden)))) == 22,
         "Schreier/class counts")
    return dict(right=right, forbidden=forbidden, target=target)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=["93", "96"])
    p.add_argument("--check", metavar="CERTIFICATE")
    args = p.parse_args()
    expected = marking(args.profile)
    if args.check:
        with open(args.check, encoding="utf-8") as f:
            data = json.load(f)
        for key in expected:
            need(data[key] == expected[key], "certificate does not match crown profile: " + key)
        result = check(data) if data["mode"] == "nonmember-dual" else verify(data)
        print(json.dumps(result, sort_keys=True))
    else:
        print(json.dumps(expected, separators=(",", ":")))


if __name__ == "__main__":
    main()
