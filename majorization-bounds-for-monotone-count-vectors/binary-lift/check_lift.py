"""Independent small checks for the parity lift and its obstructions."""

from collections import Counter
from itertools import combinations, product


def profiles(total, cap):
    if not total:
        yield ()
        return
    for v in range(min(total, cap), 0, -1):
        for tail in profiles(total - v, v):
            yield (v,) + tail


def inventories(y, n):
    """All unordered n-entry rows, grouped into partitions of floor(x/2)."""
    values = sorted(i // 2 for i, v in enumerate(y) for _ in range(v))

    def go(rest, minimum):
        if not rest:
            yield ()
            return
        seen = set()
        for indices in combinations(range(1, len(rest)), n - 1):
            chosen = (0,) + indices
            row = tuple(rest[i] for i in chosen)
            if row < minimum or row in seen:
                continue
            seen.add(row)
            remainder = [v for i, v in enumerate(rest) if i not in chosen]
            for suffix in go(remainder, row):
                yield (row,) + suffix

    yield from go(values, ())


def cuts(y, rows, c):
    d = [c - 2 * sum(row) for row in rows]
    if min(d) < 0:
        return False
    for take in product((0, 1), repeat=len(rows)):
        need = sum(v * w for v, w in zip(d, take))
        capacity = sum(min(y[2*i + 1], sum(row.count(i) * u
                         for row, u in zip(rows, take)))
                       for i in range(len(y) // 2))
        if need > capacity:
            return False
    return True


def direct(y, rows, c):
    """Search row-wise choices of odd slots independently of the cut test."""
    wanted = Counter({i: v for i, v in enumerate(y[1::2])})
    options = []
    for row in rows:
        need = c - 2 * sum(row)
        if need < 0 or need > len(row):
            return False
        options.append(set(combinations(row, need)))
    return any(Counter(v for row in selection for v in row) == wanted
               for selection in product(*options))


def witness(y, n, c, rows):
    padded = [tuple(row) + (0,) * (n - len(row)) for row in rows]
    assert all(len(row) == n and sum(row) == c for row in padded)
    assert Counter(v for row in padded for v in row) == Counter(dict(enumerate(y)))
    assert all(v >= w for v, w in zip(y, y[1:]))


def examples():
    even = [(4,), (4,), (1, 3), (1, 3), (2, 2), (1,)*4, (1,)*4]
    odd = [(5,), (1, 4), (2, 3)] + [(1,)*5]*3
    for n in range(4, 19):
        witness((7*n - 16, 10, 2, 2, 2), n, 4, even)
        if n >= 6:
            witness((6*n - 20, 16, 1, 1, 1, 1), n, 5, odd)
    y = (2, 2, 2, 1, 1, 1)
    bad = [(0, 0, 2), (0, 0, 2), (1, 1, 1)]
    good = [(0, 0, 2), (0, 1, 2), (0, 1, 1)]
    assert not cuts(y, bad, 6) and not direct(y, bad, 6)
    assert cuts(y, good, 6) and direct(y, good, 6)
    witness(y, 3, 6, [(0, 1, 5), (0, 2, 4), (1, 2, 3)])
    print('Both obstruction families and the two quotient partitions verified.')


def verify():
    cases = choices = valid = 0
    for n in range(2, 5):
        for m in range(1, 4):
            for y in profiles(n*m, n*m):
                c, rem = divmod(sum(i*v for i, v in enumerate(y)), m)
                if rem or not c or c < len(y) - 1:
                    continue
                cases += 1
                odd = sum(y[1::2])
                assert 2*odd <= n*m and (c % 2 == 0 or odd >= m)
                x = y + (0,)*3
                for i in range(0, len(y) - 1, 2):
                    a, b, e, f = x[i:i+4]
                    assert (a-b)+(e-f) <= (a+b)-(e+f)
                any_lift = False
                for rows in inventories(y, n):
                    choices += 1
                    ok = direct(y, rows, c)
                    assert ok == cuts(y, rows, c), (y, rows)
                    valid += int(ok)
                    any_lift |= ok
                assert any_lift
    print(f'{cases} admissible profiles, {choices} unordered quotient partitions, '
          f'{valid} liftable partitions.')


if __name__ == '__main__':
    examples()
    verify()
