"""Exhaustive check of the two bounds for monotone profiles of bounded mass."""
from itertools import accumulate


def profiles(mass, ceiling=None):
    if mass == 0:
        yield ()
        return
    for height in range(min(mass, ceiling or mass), 0, -1):
        for suffix in profiles(mass - height, height):
            yield (height,) + suffix


def check(y, n, m, c):
    x = [i for i, count in enumerate(y) for _ in range(count)]
    r = n - 1
    assert len(x) == n * m and sum(x) == c * m and max(x) <= c
    for a in range(c // n + 1):
        b = c - r * a
        assert sum(max(a-i, 0) for i in x) >= sum(max(i-b, 0) for i in x)
    high = [sum(x[j:j + r]) for j in range(0, r * m, r)]
    target = [c - i for i in x[r * m:][::-1]]
    low = [0] * m
    for j in range(0, r * m, m):
        low = sorted(a + b for a, b in zip(reversed(low), x[j:j + m]))
    assert sum(low) == sum(target) == sum(high)
    for l, t, h in zip(accumulate(low), accumulate(target), accumulate(high)):
        assert l >= t >= h


def verify(limit=36):
    count = 0
    for mass in range(2, limit + 1):
        sizes = [(mass // m, m) for m in range(1, mass // 2 + 1) if mass % m == 0]
        for y in profiles(mass):
            moment = sum(i * v for i, v in enumerate(y))
            for n, m in sizes:
                c, rem = divmod(moment, m)
                if rem == 0 and c >= len(y) - 1:
                    check(y, n, m, c)
                    count += 1
    print(f"Two bounds and all deficits checked on {count} profiles with n*m <= {limit}.")


if __name__ == "__main__":
    verify()
