"""Exact finite checks for equations (6)--(10) of the Fourier algebra paper.

Author: GPT 6.3 Astra
Python 3.10 or later. Only the standard library is needed.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random


def weights(parts, budget):
    """All nonnegative tuples of the given length with sum at most budget."""
    if parts == 0:
        yield ()
        return
    for h in range(budget + 1):
        for tail in weights(parts - 1, budget - h):
            yield (h,) + tail


def dimension(gaps):
    m = len(gaps) + 1
    t = sum(gaps)
    d = 1
    for r in range(1, m):
        by_gap = prod(1 + Fraction(sum(gaps[i:i + r]), r) for i in range(m - r))
        assert by_gap >= 1 + Fraction(t, r)
        d *= by_gap
    assert d.denominator == 1
    if t >= 2:
        assert d >= Fraction(t * m * (m + 1), 6)
    return d


def check_dimensions():
    cases = central = 0
    for m in range(6, 11):
        for gaps in weights(m - 1, 7):
            t = sum(gaps)
            d = dimension(gaps)
            cases += 1
            if (sum(i * b for i, b in enumerate(gaps, start=1)) - 1) % m:
                continue
            central += 1
            assert t >= 1
            if t == 1:
                assert gaps[0] == 1 and d == m
            else:
                assert d >= m * t
    for n in (2, 3):
        m = 6 * n * n
        for k in (1, 2, 7):
            gaps = (k,) + (0,) * (m - 3) + (k - 1,)
            d = dimension(gaps)
            if k > 1:
                assert d >= m * n * n * sum(gaps)
    print(f"Weyl products: {cases} small weights, {central} with central weight one, "
          "and 6 larger weights.")


def check_wedges():
    count = 0
    for m in range(2, 10):
        for h in range(1, m):
            basis = list(combinations(range(m), h))
            for i, k in permutations(range(m), 2):
                image = set()
                for wedge in basis:
                    if k not in wedge or i in wedge:
                        continue
                    target = tuple(sorted(i if x == k else x for x in wedge))
                    assert target not in image
                    image.add(target)
                    count += 1
    print(f"Exterior differentials: {count} nonzero basis images.")


def check_flip():
    # Average over signed permutations. Their matrix entries obey exactly the
    # same second moment identity as the Haar integral used for the flip.
    count = 0
    for m in range(2, 5):
        group = list(product(permutations(range(m)), product((-1, 1), repeat=m)))
        for i, j, k, l in product(range(m), repeat=4):
            total = sum(s[k] * s[j] for p, s in group if p[k] == i and p[j] == l)
            assert total * m == len(group) * int(i == l and k == j)
            count += 1
    print(f"Flip identity: {count} entries.")


def check_corner():
    rng = Random(492172)
    count = 0
    for n in range(1, 5):
        m = 6 * n * n
        for _ in range(15):
            # A signed permutation u, v = z u^{-1}, and dv = v E_{a,n+b}.
            p = rng.sample(range(m), m)
            sign = [rng.choice((-1, 1)) for _ in range(m)]
            z = rng.choice((-1, 1))
            u = lambda i, k: sign[k] * int(i == p[k])
            v = lambda k, j: z * sign[k] * int(j == p[k])
            x = {(a, b): rng.randrange(-8, 9) for a, b in product(range(n), repeat=2)}
            y = {(a, b): rng.randrange(-8, 9) for a, b in x}
            value = sum(x[i, j] * u(i, k) * v(k, n + j)
                        for i, j in x for k in range(m))
            assert value == 0
            pairing = 0
            for a, b in x:
                # Right derivative of the coefficient sum before division by m.
                derivative = sum(x[i, b] * u(i, k) * v(k, a)
                                 for i in range(n) for k in range(m))
                assert derivative == z * x[a, b]
                pairing += z * derivative * y[a, b]
                count += 1
            assert pairing == sum(x[key] * y[key] for key in x)
    print(f"Off-diagonal coefficients: {count} derivatives.")


if __name__ == "__main__":
    check_dimensions()
    check_wedges()
    check_flip()
    check_corner()
