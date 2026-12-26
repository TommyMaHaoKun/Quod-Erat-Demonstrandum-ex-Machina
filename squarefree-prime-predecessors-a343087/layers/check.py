"""Exact tests for Integers with a prescribed power as divisor count.

Uses only Python's standard library. No floating-point arithmetic enters the checks.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod


def primes_up_to(limit):
    ans = []
    for p in range(2, limit + 1):
        if all(p % q for q in ans if q <= isqrt(p)):
            ans.append(p)
    return tuple(ans)


PRIMES = primes_up_to(1200)


@lru_cache(None)
def factors(s):
    """Prime factors in nonincreasing order, with multiplicities."""
    ans = []
    for p in PRIMES:
        if p * p > s:
            break
        while s % p == 0:
            s //= p
            ans.append(p)
    if s > 1:
        assert s <= PRIMES[-1] ** 2
        ans.append(s)
    return tuple(reversed(ans))


@lru_cache(None)
def divisors(s):
    out = [1]
    for p, e in Counter(factors(s)).items():
        out = [d * p**j for d in out for j in range(e + 1)]
    return tuple(sorted(out))


def ordinary(groups, offset=0):
    assert offset + len(groups) <= len(PRIMES)
    return prod(PRIMES[offset + i] ** (g - 1) for i, g in enumerate(groups))


@lru_cache(None)
def minimum(s, cap, offset):
    """Minimize over all nonincreasing multiplicative partitions of s."""
    if s == 1:
        return 1, ()
    fs = factors(s)
    if fs[0] > cap:
        return None
    best, groups = ordinary(fs, offset), fs
    p = PRIMES[offset]
    for d in divisors(s)[1:]:
        if d > cap or d - 1 >= best.bit_length():
            break
        cost = p ** (d - 1)
        if cost >= best:
            break
        rest = minimum(s // d, d, offset + 1)
        if rest is not None and cost * rest[0] < best:
            best, groups = cost * rest[0], (d,) + rest[1]
    return best, groups


@lru_cache(None)
def binary_minimum(h):
    costs = []
    if h:
        assert h <= len(PRIMES)
        for p in PRIMES[:h]:
            t = p
            while t <= PRIMES[h - 1]:
                costs.append(t)
                t *= t
    return prod(sorted(costs)[:h])


def check_layers(s, value, groups):
    fs = factors(s)
    assert prod(groups) == s and ordinary(groups) == value
    assert list(groups) == sorted(groups, reverse=True)
    assert value <= ordinary(fs)
    used = 1
    lower = 1
    for j in range(2, max(fs, default=1) + 1):
        count = sum(r >= j for r in fs)
        indices = [sum(r >= j for r in factors(g)) for g in groups]
        y = prod(p ** (2**b - 1) for p, b in zip(PRIMES, indices))
        assert prod(2**b for b in indices) == 2**count
        assert y >= binary_minimum(count)
        used *= y
        lower *= binary_minimum(count)
    assert value % used == 0 and value >= lower


def check_prices(k, n, value):
    """Compare exact optimum, the pointwise bound and the constructed pairs."""
    fs = factors(k)
    Q = max(fs)
    kinds = sorted(set(fs))
    X = {j: PRIMES[n * sum(r >= j for r in fs) - 1] for j in range(2, Q + 1)}
    price = {r: prod(X[j] for j in range(2, r + 1)) for r in kinds}
    candidates = []
    for d in divisors(k**n)[1:]:
        # exp(F) <= X[2]^((Q-1) n h) / 2^(d-1).
        if d - 1 >= X[2].bit_length() * (Q - 1) * n * len(fs):
            break
        candidates.append((d, prod(price[r] for r in factors(d))))
    upper, main = Fraction(1), Fraction(1)
    selected = []
    for p in PRIMES[:n * len(fs)]:
        base = max(Fraction(1), *(Fraction(price[r], p ** (r - 1)) for r in kinds))
        local = base
        for d, numerator in candidates:
            if d - 1 < numerator.bit_length():
                local = max(local, Fraction(numerator, p ** (d - 1)))
        upper *= local / base
        extra, r = max((Fraction(price[r], p ** (Q * (r - 1))), r) for r in kinds)
        if extra > 1:
            selected.append((p, r))
            main *= extra
    initial = ordinary(sorted(fs * n, reverse=True))
    gain = Fraction(initial, value)
    assert gain <= upper
    left = Counter(fs * n)
    for _, r in selected:
        left[r] -= 1
    if any(v < 0 for v in left.values()) or left[Q] < len(selected):
        return False
    assert tuple(p for p, _ in selected) == PRIMES[:len(selected)]
    singles = sorted(left.elements(), reverse=True)
    assigned = singles[:]
    for i, (_, r) in enumerate(selected):
        assert assigned[i] == Q
        assigned[i] *= r
    assert prod(assigned) == k**n
    changes = prod(p ** (Q * (r - 1)) for p, r in selected)
    constructed = ordinary(singles) * changes
    assert ordinary(assigned) == constructed
    assert value <= constructed
    assert Fraction(initial, constructed) <= main
    return True


def main():
    for s in range(1, 513):
        value, groups = minimum(s, s, 0)
        check_layers(s, value, groups)
    for n in range(1, 65):
        assert minimum(2**n, 2**n, 0)[0] == binary_minimum(n)
    expected = [2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48]
    assert [sum(p <= u*u for p in PRIMES) for u in range(2, 16)] == expected
    for n in range(1, 61):
        assert binary_minimum(3*n) > prod(PRIMES[:n]) * prod(PRIMES[:2*n])
    for n in range(1, 13):
        threshold = minimum(6**n, 6**n, 0)[0]
        assert threshold >= binary_minimum(n) * binary_minimum(2*n)
        for k in range(8, 31, 2):
            assert minimum(k**n, k**n, 0)[0] > threshold
    print("Verified prime counts, 60 binary comparisons and 144 strict alternatives to base 6.")
    checks, feasible = 0, 0
    print("k n bits distinct grouped-divisor-factors")
    for k in (2, 3, 4, 6, 10, 12, 15, 18, 30):
        for n in range(1, 13):
            s = k**n
            value, groups = minimum(s, s, 0)
            check_layers(s, value, groups)
            feasible += check_prices(k, n, value)
            checks += 1
            if n == 12:
                print(k, n, value.bit_length(), len(groups), [g for g in groups if len(factors(g)) > 1])
    print(f"Verified s = 1..512, binary n = 1..64 and {checks} fixed-base cases.")
    print(f"Pair construction feasible in {feasible} of {checks} fixed-base cases.")


if __name__ == "__main__":
    main()
