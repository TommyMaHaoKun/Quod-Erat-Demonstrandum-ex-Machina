"""Integer-coordinate specification and certificate checker for the six-polytope.

Python 3.10+, standard library only. Run without arguments for self-tests.
'check FILE' checks a JSON certificate. 'search' enumerates the six-dimensional
integer examples in deterministic order. Existence and termination follow from
the mathematical proof and rational perturbation. The search has no practical
time estimate and the self-tests do not attempt to find the six-polytope.

A certificate contains a list 'representatives' of six-dimensional integer
vectors v_i and a zero-based permutation 'rotation'. Vertices are ordered
v_0, -v_0, v_1, -v_1, ... . Opposite pairs are read from this order.
"""

import argparse
from collections import defaultdict, deque
from itertools import combinations, permutations, product
import json
from pathlib import Path


def det(rows):
    """Bareiss elimination with exact pivoting and row swaps."""
    a = [list(row) for row in rows]
    n = len(a)
    sign = previous = 1
    for i in range(n - 1):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        p = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k] = (a[j][k] * p - a[j][i] * a[i][k]) // previous
        previous = p
    return sign * a[-1][-1]


def vertices(reps):
    return tuple(x for v in reps for x in (tuple(v), tuple(-a for a in v)))


def facets(points):
    """Return all simplex facets, or None if a dimension/vertex/simpliciality test fails."""
    d = len(points[0])
    result = set()
    for indices in combinations(range(len(points)), d):
        rows = [points[i] for i in indices]
        denominator = det(rows)
        if not denominator:
            continue
        # Solve M n = 1, clearing denominators. A supporting hyperplane
        # cannot go through the interior point 0 of a spanning paired set.
        sign = 1 if denominator > 0 else -1
        normal = [
            sign * det([row[:j] + (1,) + row[j + 1:] for row in rows])
            for j in range(d)
        ]
        bound = abs(denominator)
        values = [sum(a * b for a, b in zip(normal, p)) for p in points]
        if max(values) != bound:
            continue
        if values.count(bound) != d:
            return None
        result.add(frozenset(indices))
    if not result or set.union(*(set(f) for f in result)) != set(range(len(points))):
        return None
    return result


def image(facet, permutation):
    return frozenset(permutation[i] for i in facet)


def rotations_condition(p):
    # a(i)=i xor 1. Check b^3=1, aba=b^2, and a moved pair.
    return (all(p[p[p[i]]] == i and (p[i ^ 1] ^ 1) == p[p[i]] for i in range(len(p)))
            and any(p[i ^ 1] != (p[i] ^ 1) for i in range(len(p))))


def automorphisms(family):
    """Propagate a bijection on one facet using the two facets incident to a ridge."""
    n = 1 + max(max(f) for f in family)
    base = min(tuple(sorted(f)) for f in family)
    neighbors = defaultdict(list)
    for f in family:
        for i in f:
            neighbors[f - {i}].append(i)
    if any(len(extras) != 2 for extras in neighbors.values()):
        raise ValueError("Expected two simplex facets per ridge")

    def extend(target):
        p = {i: j for i, j in zip(base, target)}
        used = set(target)
        queue = deque([frozenset(base)])
        seen = set(queue)
        while queue:
            f = queue.popleft()
            for i in sorted(f):
                r = f - {i}
                other = next(k for k in neighbors[r] if k != i)
                rr = image(r, p)
                if rr not in neighbors or p[i] not in neighbors[rr]:
                    return None
                target_other = next(k for k in neighbors[rr] if k != p[i])
                if other in p:
                    if p[other] != target_other:
                        return None
                elif target_other in used:
                    return None
                else:
                    p[other] = target_other
                    used.add(target_other)
                g = r | {other}
                if g not in seen:
                    seen.add(g)
                    queue.append(g)
        if len(p) != n or seen != family:
            return None
        out = tuple(p[i] for i in range(n))
        return out if {image(f, out) for f in family} == family else None

    for f in sorted(tuple(sorted(f)) for f in family):
        for target in permutations(f):
            p = extend(target)
            if p is not None:
                yield p


def check(data, d=6):
    """Verify a certificate independently of the enumeration and propagation."""
    if not isinstance(data, dict):
        raise ValueError("Expected a JSON object")
    reps, p = data.get("representatives"), data.get("rotation")
    if not isinstance(reps, (list, tuple)) or len(reps) < d:
        raise ValueError("Too few opposite pairs")
    if any(not isinstance(v, (list, tuple)) or len(v) != d
           or not all(type(a) is int for a in v) for v in reps):
        raise ValueError("Expected integer vectors of the indicated dimension")
    points = vertices(reps)
    if len(set(points)) != len(points):
        raise ValueError("A pair is repeated or contains zero")
    if not isinstance(p, (list, tuple)) or not all(type(i) is int for i in p) \
            or sorted(p) != list(range(len(points))):
        raise ValueError("Expected a vertex permutation")
    family = facets(points)
    if not family:
        raise ValueError("Expected all vertices of a full-dimensional simplicial polytope")
    if {image(f, p) for f in family} != family:
        raise ValueError("The permutation fails the facet test")
    if not rotations_condition(p):
        raise ValueError("The dihedral relations or the moved pair test failed")
    i = next(i for i in range(len(p)) if p[i ^ 1] != (p[i] ^ 1))
    return {"dimension": d, "vertices": len(p), "facets": len(family),
            "witness": i, "rotation_of_opposite": p[i ^ 1], "opposite_of_rotation": p[i] ^ 1}


def candidates(d, height):
    grid = [v for v in product(range(-height, height + 1), repeat=d)
            if v > (0,) * d]
    for count in range(d, len(grid) + 1):
        for reps in combinations(grid, count):
            if any(abs(a) == height for v in reps for a in v):
                yield reps


def search(d=6):
    height = 1
    while True:
        for reps in candidates(d, height):
            family = facets(vertices(reps))
            if family:
                for p in automorphisms(family):
                    if rotations_condition(p):
                        data = {"representatives": reps, "rotation": p}
                        check(data, d)
                        return data
        height += 1


def self_test():
    assert det(((0, 2, 3), (4, 5, 6), (7, 8, 11))) == -13
    assert det(((0, 1), (1, 0))) == -1
    assert det(((1, 2), (2, 4))) == 0
    for d, num_automorphisms in ((2, 8), (3, 48), (4, 384)):
        reps = [tuple(int(i == j) for j in range(d)) for i in range(d)]
        family = facets(vertices(reps))
        assert family is not None and len(family) == 2 ** d
        group = set(automorphisms(family))
        assert len(group) == num_automorphisms
        assert all(p[i ^ 1] == (p[i] ^ 1) for p in group for i in range(2 * d))
    # The cube has quadrilateral facets.
    assert facets(vertices([(1, x, y) for x, y in product((-1, 1), repeat=2)])) is None
    # A degenerate list and a list containing non-extreme points.
    assert facets(vertices([(1, 0), (3, 0)])) is None
    assert facets(vertices([(1, 0), (2, 0), (0, 1)])) is None
    # A centrally symmetric hexagon has a dihedral group of order twelve.
    family = facets(vertices([(1, 0), (0, 1), (1, 1)]))
    assert len(set(automorphisms(family))) == 12
    # A regular S_3-set of six indices has the required permutation relations.
    assert rotations_condition((2, 5, 4, 1, 0, 3))
    cases = list(candidates(2, 1))
    assert len(cases) == 11
    assert not any(rotations_condition(p) for reps in cases
                   if (family := facets(vertices(reps))) for p in automorphisms(family))
    print("Exact determinant, face, automorphism, and enumeration tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["test", "check", "search"], nargs="?", default="test")
    parser.add_argument("file", nargs="?", type=Path)
    args = parser.parse_args()
    if args.operation == "check":
        if args.file is None:
            parser.error("check requires a JSON file")
        print(json.dumps(check(json.loads(args.file.read_text(encoding="utf-8"))), indent=2))
    elif args.operation == "search":
        print(json.dumps(search(), indent=2))
    else:
        self_test()


if __name__ == "__main__":
    main()
