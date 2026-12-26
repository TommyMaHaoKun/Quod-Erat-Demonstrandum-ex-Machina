"""Verify the two minima in OEIS A343087 for n = 1,...,304.

GPT 6.3 Astra.  Python 3.9+.  A single optional dependency speeds up
modular arithmetic.  No probable-prime oracle is used.
"""
from bisect import bisect_right
from math import isqrt, prod
from pathlib import Path

try:
    from flint import fmpz as Z
except ImportError:
    Z = int


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime_powers(bound):
    """All costs p^(2^j) <= bound, with p prime."""
    primes = []
    costs = []
    for p in range(2, bound + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            primes.append(p)
            x = p
            while x <= bound:
                costs.append(x)
                x *= x
    return primes, sorted(costs)


BOUND = 5000
PRIMES, COSTS = prime_powers(BOUND)
P = set(PRIMES)
D = [1]
for cost in COSTS:
    D.append(D[-1] * cost)


def selections(k, stop, limit):
    """Every k-subset of COSTS[:stop] with product <= limit, exactly once."""
    if k == 0:
        yield ()
        return
    # The other k-1 factors cost at least D[k-1].
    last = bisect_right(COSTS, limit // D[k-1], 0, stop)
    for i in range(k-1, last):
        x = COSTS[i]
        for tail in selections(k-1, i, limit // x):
            yield (x,) + tail


def check_order(q, a, primes):
    """Lucas criterion, computing all complementary powers by recursion."""
    z = Z(q)
    a = Z(a)
    require(pow(a, q-1, z) == 1, "Fermat congruence failed")

    def visit(b, factors):
        if len(factors) == 1:
            require(b != 1, "order too small")
            return
        h = len(factors) // 2
        left, right = factors[:h], factors[h:]
        visit(pow(b, prod(right), z), left)
        visit(pow(b, prod(left), z), right)

    visit(pow(a, (q-1) // prod(primes), z), primes)


def check_row(n, q, position, base):
    require(0 < q-1 < D[2*n], "composite bound")
    require(q-1 <= BOUND * D[n-1], "cost list truncates search")
    rejected = accepted = 0
    for values in selections(n, len(COSTS), q-1):
        # Raising exponent 2^j - 1 to 2^(j+1) - 1 requires every earlier increment.
        values = set(values)
        if any(x not in P and isqrt(x) not in values for x in values):
            continue
        m = prod(values)
        if m == q-1:
            check_order(q, base, sorted(values & P))
            accepted += 1
        else:
            require(m < q-1, "invalid search limit")
            # A single failed Fermat congruence proves compositeness.
            z = Z(m+1)
            require(any(pow(Z(a), m, z) != 1 for a in (2, 3, 5, 7, 11) if a < z),
                    f"no witness against candidate {m+1}")
            rejected += 1
    require(accepted == 1, "missing or duplicate target")
    require(rejected + 1 == position, "wrong rank")
    return rejected


def main():
    path = Path(__file__).with_name("minima.tsv")
    header, *rows = path.read_text(encoding="ascii").splitlines()
    require(header == "n\tprime\tposition\tbase", "wrong header")
    require(len(rows) == 304, "wrong table length")
    total = 0
    for i, row in enumerate(rows, 1):
        n, q, pos, a = map(int, row.split("\t"))
        require(n == i, "missing or disordered row")
        total += check_row(n, q, pos, a)
        if i % 50 == 0:
            print(f"Checked 1 through {i}", flush=True)
    print(f"Verified both minima in {len(rows)} rows. Excluded {total} smaller candidates.")


if __name__ == "__main__":
    main()
