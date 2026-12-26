"""Exact finite check for the minimum-support theorem. Python 3.9+, standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd


@lru_cache(maxsize=5000)
def det(a):
    if not a:
        return 1
    return sum((-1) ** i * v * det(tuple(row[:i] + row[i+1:] for row in a[1:]))
               for i, v in enumerate(a[0]) if v)


def restrict(a, cols):
    return tuple(tuple(row[j] for j in cols) for row in a)


def full_divisor(a, k):
    return gcd(*(det(restrict(a, cols))
                 for cols in combinations(range(k), len(a))))


def replace(a, i, row):
    return a[:i] + (row,) + a[i+1:]


def vector(t, k):
    return tuple(t.count(i) for i in range(k))


def candidates(k, n):
    """All antichains with full support and between 1 and k-1 members."""
    types = list(combinations_with_replacement(range(k), n))

    def visit(taken, rest):
        if len(set(sum(taken, ()))) == k:
            yield tuple(vector(t, k) for t in taken)
        if len(taken) < k - 1:
            for i, t in enumerate(rest):
                # The tuples are in lexicographic order. A later tuple
                # cannot be componentwise smaller than t.
                remain = [u for u in rest[i+1:] if any(x > y for x, y in zip(t, u))]
                yield from visit(taken + (t,), remain)

    return visit((), types)


def decreasing_index(a, k, types):
    """Find a new admissible row with every expansion coefficient < 1."""
    r = len(a)
    for cols in combinations(range(k), r):
        small = restrict(a, cols)
        d = det(small)
        if d:
            break
    else:
        raise ValueError("Expected independent rows")

    for t in types:
        if t in a:
            continue
        restricted = tuple(t[j] for j in cols)
        b = tuple(det(replace(small, i, restricted)) * (1 if d > 0 else -1)
                  for i in range(r))
        if not 0 < max(b) < abs(d):
            continue
        if all(sum(x * row[j] for x, row in zip(b, a)) == abs(d) * t[j]
               for j in range(k)):
            return True
    return False


def certify(k, n):
    types = [vector(t, k) for t in combinations_with_replacement(range(k), n)]
    tally = Counter()
    for a in candidates(k, n):
        r = len(a)
        d = full_divisor(a, k)
        if d == 0:
            continue
        tally["independent"] += 1
        g = gcd(*(full_divisor(a[:i] + a[i+1:], k) for i in range(r)))
        if (n * g) % d == 0:
            tally["divides"] += 1
            continue
        if r == k - 1:
            # The signed maximal minors span the right kernel.
            z = tuple((-1)**j * det(tuple(row[:j] + row[j+1:] for row in a))
                      for j in range(k))
            if not (all(x < y for x, y in zip(z, z[1:])) or
                    all(x > y for x, y in zip(z, z[1:]))):
                tally["excluded"] += 1
                continue
        if not decreasing_index(a, k, types):
            raise ValueError(("No certificate found", a))
        tally["replacement"] += 1
    print("k =", k, "n =", n, dict(tally))


def check_small_examples():
    # (support, profile, number of coordinates, centre, multiplier,
    #  type multiplicities in increasing lexicographic order, special value)
    examples = [
        ((0, 1, 2, 3, 4, 6, 10), (1, 1, 1, 1, 1, 2, 1), 3, 12, 6,
         (3, 3, 3, 3, 3, 1), 1),
        ((0, 2, 3, 6, 7, 18), (1, 1, 1, 1, 1, 1), 4, 24, 12,
         (4, 4, 4, 4, 2), 2),
        ((0, 2, 3, 5, 9), (1, 1, 2, 2, 4), 5, 27, 2, (1, 1, 1, 1), 0),
        ((0, 16, 20, 21, 25), (1, 4, 2, 1, 1), 6, 100, 4, (1, 1, 1, 3), 25),
    ]
    for support, p, n, c, h, weights, v in examples:
        assert n * sum(x * t for x, t in zip(support, p)) == c * sum(p)
        types = [u for u in combinations_with_replacement(support, n) if sum(u) == c]
        assert len(types) == len(weights)
        assert all(sum(w * u.count(x) for w, u in zip(weights, types)) == h * t
                   for x, t in zip(support, p))
        g = gcd(*(u.count(v) for u in types))
        assert n * p[support.index(v)] % g
        print("n =", n, "types", types)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O")
    for k, n in [(5, 3), (6, 3), (5, 4)]:
        certify(k, n)
    check_small_examples()
