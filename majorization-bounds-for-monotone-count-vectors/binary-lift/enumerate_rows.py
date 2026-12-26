"""Reconstruct quotient partitions by distributing counts over rows.

This check first generates the full set of admissible count vectors by
their successive differences. For the lift count, distribute the original
integer histogram directly into rows of the required sum, then halve entries.
No cut computation is used here.
"""
from itertools import combinations_with_replacement, product


def profiles(total):
    # Each unit of the difference at position h costs h+1 slots.
    def add(k, remaining, above, prefix):
        if k == 1:
            yield tuple(reversed(prefix + [remaining + above]))
            return
        for count in range(remaining // k + 1):
            value = above + count
            yield from add(k - 1, remaining - k * count, value,
                           prefix + [value] if value else prefix)
    yield from add(total, total, 0, [])


def arrange(hist, n, m, target):
    """Generate one ordered representative per unordered row multiset."""
    rows = list(combinations_with_replacement(range(len(hist)), n))
    freq = {r: tuple(r.count(i) for i in range(len(hist))) for r in rows
            if target is None or sum(r) == target}
    def recur(rest, left, order):
        if left == 1:
            row = tuple(k for k, count in enumerate(rest) for _ in range(count))
            if row >= order and row in freq:
                yield (row,)
            return
        for r, counts in freq.items():
            if r < order or any(x > y for x, y in zip(counts, rest)):
                continue
            rem = tuple(y - x for x, y in zip(counts, rest))
            for result in recur(rem, left - 1, r):
                yield (r,) + result
    yield from recur(hist, m, ())


def main():
    cases = quotient_count = solvable = 0
    for n, m in product(range(2, 5), range(1, 4)):
        for profile in profiles(m * n):
            assert sum(profile) == m * n
            c, r = divmod(sum(i * y for i, y in enumerate(profile)), m)
            if r or not c or c < len(profile) - 1:
                continue
            cases += 1
            q = [sum(profile[i:i+2]) for i in range(0, len(profile), 2)]
            counted = set(arrange(q, n, m, None))
            lifted = {tuple(sorted(tuple(x // 2 for x in row) for row in rows))
                      for rows in arrange(profile, n, m, c)}
            assert lifted and lifted <= counted
            quotient_count += len(counted)
            solvable += len(lifted)
    assert (cases, quotient_count, solvable) == (68, 1167, 101)
    print(cases, "profiles,", quotient_count, "partitions,", solvable, "liftable partitions.")


if __name__ == "__main__":
    main()
