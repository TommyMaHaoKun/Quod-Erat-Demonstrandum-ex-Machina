"""Compare the coset word formula, direct counts and character degrees.

Author: GPT 6.3 Astra
Run with Python 3.10 or later. The script uses only the standard library.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


def recover(moments):
    """Exact Gaussian elimination at the nodes 1/d^2."""
    n = len(moments)
    a = [[Q(1, d ** (2 * k)) for d in range(1, n + 1)] + [p]
         for k, p in enumerate(moments)]
    for j in range(n):
        pivot = a[j][j]
        assert pivot != 0
        a[j] = [x / pivot for x in a[j]]
        for i in range(n):
            if i != j:
                scale = a[i][j]
                a[i] = [x - scale * y for x, y in zip(a[i], a[j])]
    weights = {d: row[-1] for d, row in enumerate(a, 1) if row[-1]}
    assert sum(weights.values()) == 1 and min(weights.values()) > 0
    return weights


def cost(weights):
    return sum(w * d for d, w in weights.items())


def check(name, group, subgroup, identity, mul, degrees):
    group, subgroup = set(group), set(subgroup)
    inv = {a: next(b for b in group if mul(a, b) == identity) for a in group}

    def comm(a, b):
        return mul(mul(a, b), inv[mul(b, a)])

    def product_set(x, y):
        return frozenset(mul(a, b) for a in x for b in y)

    assert all(comm(a, b) == identity for a, b in product(subgroup, repeat=2))
    assert all(mul(mul(x, h), inv[x]) in subgroup
               for x in group for h in subgroup)
    cosets = {product_set([g], subgroup) for g in group}
    n = len(cosets)
    assert n * len(subgroup) == len(group)

    # Count the image sets, without using element multiplicities.
    images = Counter()
    for left, right in product(cosets, repeat=2):
        images[frozenset(comm(x, y) for x in left for y in right)] += 1
    states = Counter({frozenset([identity]): 1})
    # Independent direct count with all multiplicities.
    counts = Counter(comm(x, y) for x, y in product(group, repeat=2))
    elements = Counter({identity: 1})
    moments = []
    for k in range(n):
        assert sum(states.values()) == n ** (2 * k)
        p = sum(Q(c, len(s)) for s, c in states.items() if identity in s) / n ** (2 * k)
        direct = Q(elements[identity], len(group) ** (2 * k))
        assert p == direct
        moments.append(p)
        new_states = Counter()
        for x, a in states.items():
            for y, b in images.items():
                new_states[product_set(x, y)] += a * b
        states = new_states
        new_elements = Counter()
        for x, a in elements.items():
            for y, b in counts.items():
                new_elements[mul(x, y)] += a * b
        elements = new_elements

    weights = recover(moments)
    expected = {d: Q(m * d * d, len(group)) for d, m in Counter(degrees).items()}
    assert weights == expected
    assert cost(weights) == Q(sum(d ** 3 for d in degrees), len(group))
    print(f"{name:15} index {n:2}   AM = {str(cost(weights)):>7}   weights {weights}")
    return moments


def dihedral(q):
    def mul(a, b):
        return ((a[0] + (-1) ** a[1] * b[0]) % q, (a[1] + b[1]) % 2)

    linear = 2 if q % 2 else 4
    return check(f"Dihedral {2*q}", product(range(q), range(2)),
                 product(range(q), [0]), (0, 0), mul,
                 [1] * linear + [2] * ((2*q-linear) // 4))


def symmetric(alternating):
    identity = tuple(range(4))
    group = list(permutations(range(4)))
    if alternating:
        group = [x for x in group if sum(a > b for i, a in enumerate(x)
                                         for b in x[i+1:]) % 2 == 0]

    def mul(a, b):
        return tuple(a[i] for i in b)

    klein = {x for x in group if mul(x, x) == identity and
             (x == identity or all(i != x[i] for i in range(4)))}
    return check("A4" if alternating else "S4", group, klein, identity, mul,
                 [1, 1, 1, 3] if alternating else [1, 1, 2, 3, 3])


def heisenberg(p):
    def mul(a, b):
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p,
                (a[2] + b[2] + a[0]*b[1]) % p)

    return check(f"Heisenberg {p}", product(range(p), repeat=3),
                 product(range(p), [0], range(p)), (0, 0, 0), mul,
                 [1] * (p*p) + [p] * (p-1))


if __name__ == "__main__":
    dihedral(3)
    dihedral(8)
    dihedral(17)
    symmetric(True)
    symmetric(False)
    heisenberg(3)
    heisenberg(5)

    # For Z^r semidirect C_q with faithful action, the commutator
    # (1-R^b)x + (R^a-1)y has infinite image unless a=b=0.
    # Only the all-identity coset tuple contributes, even for a product
    # of independent commutators. The q=4 example is the quarter-turn
    # action on Z^2. The q=2 example is infinite dihedral.
    for q in (2, 4):
        w = recover([Q(1, q ** (2*k)) for k in range(q)])
        assert w == {q: Q(1)}
        print(f"Infinite semidirect product, q={q}   AM = {cost(w)}")

    # S4 times the quarter-turn group has index 6*4 over V4 times Z^2.
    # Its finite component contributes the S4 moments at every order.
    finite_degrees = (1, 1, 2, 3, 3)
    moments = [sum(Q(d*d, 24*d**(2*k)) for d in finite_degrees) /
               4**(2*k) for k in range(24)]
    w = recover(moments)
    assert w == {4: Q(1, 12), 8: Q(1, 6), 12: Q(3, 4)}
    print(f"S4 times quarter-turn group   AM = {cost(w)}")
