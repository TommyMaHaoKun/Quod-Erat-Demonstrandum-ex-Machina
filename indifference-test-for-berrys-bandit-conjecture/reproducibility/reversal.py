"""Reproduce the preference reversals by two exact finite-horizon recursions.

This file uses only the Python standard library. The functions value and actions
implement the original Bellman equations. The separate function advantage
implements the exchange recurrence proved in the paper.
"""
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def value(n, a, b, c, d):
    if n == 0:
        return F(0)
    return max(actions(n, a, b, c, d))


def actions(n, a, b, c, d):
    left = (a * (1 + value(n - 1, a + 1, b, c, d))
            + b * value(n - 1, a, b + 1, c, d)) / (a + b)
    right = (c * (1 + value(n - 1, a, b, c + 1, d))
             + d * value(n - 1, a, b, c, d + 1)) / (c + d)
    return left, right


@lru_cache(None)
def advantage(h, a, b, c, d):
    p, q = a / (a + b), c / (c + d)
    if h == 0:
        return p - q
    return (p * max(0, advantage(h - 1, a + 1, b, c, d))
            + (1 - p) * max(0, advantage(h - 1, a, b + 1, c, d))
            + q * min(0, advantage(h - 1, a, b, c + 1, d))
            + (1 - q) * min(0, advantage(h - 1, a, b, c, d + 1)))


def verify():
    a, b, c, d = F(9, 32), F(29, 32), F(9, 28), F(27, 28)
    assert 1 < a + b < c + d and a / (a + b) < c / (c + d)
    # Each lower bound is an integer in millionths. All inequalities are strict.
    bounds = {17: -137, 18: 8, 19: -46, 20: -6, 21: 88}
    for n, lo in bounds.items():
        x, y = actions(n, a, b, c, d)
        gap = x - y
        assert gap == advantage(n - 1, a, b, c, d)
        assert lo < 10**6 * gap < lo + 1
        print(f"N={n}  optimal arm={1 if gap > 0 else 2}  gap={gap}")
    print("Both recursions agree. All five rational intervals are verified.")


if __name__ == "__main__":
    verify()
