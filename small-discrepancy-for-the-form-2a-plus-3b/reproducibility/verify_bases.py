"""Arithmetic checks for Section 11 of Small discrepancy for binary linear forms.

All checks use integers. Run with Python 3.9 or newer.
"""

from collections import Counter
from itertools import product
from math import gcd


def require(test, details):
    if not test:
        raise AssertionError(details)


def level(q, m):
    """Return the largest t with q**t dividing m. The base may be composite."""
    require(q >= 2 and m != 0, (q, m))
    t = 0
    while m % q == 0:
        t += 1
        m //= q
    return t


def slot(q, k, n):
    return sum(((n // q ** (2 * j + 1)) % q) * q**j for j in range(k))


def check_words(q, k):
    Q = q**k
    P = Q * Q
    slots = [slot(q, k, n) for n in range(P)]
    require(Counter(slots) == {s: Q for s in range(Q)}, ("slot counts", q, k))

    # At multiples of P the common phase attached to pair n is one.
    # Each position in a pair occurs Q times. The geometric sum multiplied
    # by the factor for integration over one slot telescopes to zero.
    halves = Counter(slots)
    halves.update(2 * Q - 1 - s for s in slots)
    require(halves == {s: Q for s in range(2 * Q)}, ("reflection", q, k))

    # The number of translations obstructed by two endpoints is at most 4Q.
    if Q > 4:
        zero_slots = {i for i, s in enumerate(slots) if s == 0}
        require(4 * len(zero_slots) < P, ("gaps", q, k))

    # For m not divisible by P it is enough to take m mod P. If its
    # level is odd, the unselected digit yields a factor with ratio
    # exp(-2 pi i r/P). The arithmetic checks below say that this
    # ratio is not one, while its q-th power is one.
    tested = 0
    for m in range(1, P):
        v = level(q, m)
        if v % 2 == 0:
            continue
        j = 2 * k - 1 - v
        require(j % 2 == 0 and j >= 0, ("digit parity", q, k, m))
        r = m * q**j % P
        require(r and q * r % P == 0, ("geometric factor", q, k, m))
        tested += 1

    # All solutions to q*m=p*n for coprime p,q have m=p*r and n=q*r.
    # Negative r gives the same levels as positive r.
    candidates = 0
    for r in range(1, 2 * P + 1):
        v = level(q, r)
        require(level(q, q * r) == v + 1, ("shift", q, r))
        for p in range(1, q):
            if gcd(p, q) == 1:
                require(level(q, p * r) == v, ("coprimality", p, q, r))
                candidates += 1
    return 2 * P, tested, candidates


def check_coefficients():
    total = 0
    for bits in product((False, True), repeat=5):
        S = [a for a, chosen in enumerate(bits, 1) if chosen]
        for p, q in product(range(1, 17), repeat=2):
            g = gcd(p, q)
            weights = Counter(p * a + q * b for a in S for b in S)
            reduced = Counter((p // g) * a + (q // g) * b for a in S for b in S)
            swapped = Counter(q * a + p * b for a in S for b in S)
            require(weights == swapped, ("interchange", p, q, S))
            count, reduced_count = 0, 0
            for x in range(5 * (p + q) + 1):
                count += weights[x]
                if x % g == 0:
                    reduced_count += reduced[x // g]
                require(count == reduced_count, ("common factor", p, q, x, S))
                if p == q and x % p == 0:
                    ordinary = sum(a + b <= x // p for a in S for b in S)
                    require(count == ordinary, ("equal coefficients", p, x, S))
                total += 1
    return total


if __name__ == "__main__":
    data = []
    for base in range(2, 17):
        digits = 1
        while base**digits <= 256:
            data.append(check_words(base, digits))
            digits += 1
    starts, factors, candidates = map(sum, zip(*data))
    print(f"{len(data)} choices of (q,k) with 2 <= q <= 16 and 1 <= k, q^k <= 256.")
    print(f"{starts} reflected slots, {factors} nontrivial geometric sums.")
    print(f"{candidates} candidate equalities q*m=p*n checked by divisibility.")
    print(f"{check_coefficients()} ordered pair counts checked for 1 <= p,q <= 16.")
