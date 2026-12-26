"""Check finite identities and exponent inequalities in Small discrepancy for binary linear forms.

Run with Python 3.9 or newer. Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def require(test, message):
    if not test:
        raise AssertionError(message)


def verify_exponents():
    beta = F(1, 10**6)
    nu = F(2, 10**4)
    gamma = F(4, 10**3)
    d = F(5, 100)
    r = 1 / (1 - nu / 2)
    half = F("0.5")
    wide = 1 + nu / 3
    D = half - gamma + nu / 4 + 2 * beta
    bounds = []

    def check(name, lhs, rhs):
        require(isinstance(lhs, F) and isinstance(rhs, F), name)
        require(lhs < rhs, (name, lhs, rhs))
        bounds.append((name, lhs, rhs))

    check("number of marked intervals", (1 + 2 * beta) * (d + beta), F("0.051"))
    check("attenuation on a marked interval", F("1.8") - 2 * (1 - 2 * beta), F("-0.19"))
    check("Fourier norms with both logarithms", F("0.051") - F("0.8"), F("-0.74"))
    check("far spatial tail", F("0.8") + F("0.051"), F("0.9"))
    check("derivative of the residual multiplier", F("1.9") * (1 + 2 * beta) - 1, F("0.92"))
    check("independent future rates", F("1.04"), 2 * (1 - 2 * beta) / F("1.9"))
    check("small shift in group II", 1 - 2 / F("1.9"), F("-0.05"))
    check("U and its scaled derivative", -gamma + nu / 2 + 5 * beta, F("-0.003"))
    check("T and its scaled derivative", gamma + (nu - d) / 2 + 3 * beta, F("-0.01"))
    check("support of A", 1 - r * (1 - 2 * beta), -beta)
    check("supremum of A", r * (F("1.5") - gamma + 2 * beta) - 1, F("0.497"))
    check("Fourier mass of the earlier U", r * (half - gamma), D)
    check("reference density with C", F("0.26") / F("1.2"), F("0.2499"))
    check("reference density with U", (half - gamma + nu / 2 + 6 * beta) / (2 - nu), F("0.2499"))
    check("standard deviation with T", (2 * gamma + nu - d + 3 * beta) / 2, -beta / 4)
    check("spatial cutoff in the linear term", D - half, -beta / 4)
    check("standard deviation with U", F("-0.006") / 2, -beta / 4)
    check("groups I and II", 2 * gamma + 3 * beta, half - 2 * beta)
    check("threshold for unequal noise labels", wide, r)
    check("separation of the frequency bands", 1 - wide * (1 - beta), -beta)
    check("wide range, first term", D - nu / 3 + wide * (gamma + 2 * beta), F("0.499988"))
    check("wide range, second term", D - nu / 3 + beta + wide * (gamma + beta), F("0.499988"))
    check("wide range with subpower losses", F("0.499988"), half - 5 * beta)
    check("narrow range, variance", F("-0.006") + 2 * beta - 1 + wide * (2 - d + 2 * gamma + beta), F("0.96"))
    check("group III twice", (F("0.988") + 2 * beta) / 2, half - 2 * beta)
    check("group III with f or group II", F("0.497") + 2 * beta, half - 2 * beta)
    check("small-scale group II", 1 + F("1.01") * (beta - 1), -beta)
    check("summing the linear terms", F("0.25") - beta / 8, F("0.25") - beta / 20)
    check("bounded differences exponent", 2 * F(1, 16), F(1, 4))
    print(f"{len(bounds)} strict exponent comparisons in exact rational arithmetic.")
    for name, lhs, rhs in bounds:
        print(f"  {name:42} {float(lhs): .12f} < {float(rhs): .12f}")


def digit_index(n, k):
    """Read the odd-numbered bits of n with the least significant bit numbered zero."""
    return sum(((n >> (2 * i + 1)) & 1) << i for i in range(k))


def verify_slots(k):
    """Use the cyclotomic polynomial X^(q/2)+1 for a dyadic root of order q."""
    Q = 1 << k
    P = Q * Q
    length = 2 * P * Q
    starts = []
    for n in range(P):
        slot = digit_index(n, k)
        starts.extend((2 * n * Q + slot, (2 * n + 2) * Q - 1 - slot))
    require(len(set(starts)) == 2 * P, "overlap before smoothing")
    require(
        Counter(digit_index(n, k) for n in range(P)) == Counter({i: Q for i in range(Q)}),
        "unbalanced code words",
    )

    # Each unsmoothed slot has length one in these units. Its integral
    # vanishes at nonzero multiples of length. All remaining harmonics
    # have a primitive dyadic-root sum determined by the valuation.
    surviving = set()
    for valuation in range(length.bit_length() - 1):
        q = length >> valuation
        h = q // 2
        residues = Counter(i % q for i in starts)
        zero = all(residues[a] == residues[(a + h) % q] for a in residues)
        if not zero:
            surviving.add(valuation)
    require(all(v % 2 == 0 and v < 2 * k for v in surviving), "invalid Fourier mode")
    require(not (surviving & {v + 1 for v in surviving}), "2:3 collision")
    return len(starts)


def verify_walsh():
    """Check the triangular primitive and Walsh digit factorization exactly."""
    for k in range(1, 8):
        n = 1 << k
        digits = [tuple((x >> (k - 1 - i)) & 1 for i in range(k)) for x in range(n)]
        for mask in product((0, 1), repeat=k):
            selected = [i for i, b in enumerate(mask) if b]

            def sign(row):
                return (-1) ** sum(row[i] for i in selected)

            # Use the Laplace integrand with exp(-3s/n)=1/2.
            coeff = sum(sign(row) * F(1, 1 << x) for x, row in enumerate(digits)) / n
            factored = F(1)
            for i in range(k):
                factored *= (1 + (-1) ** mask[i] * F(1, 1 << (n >> (i + 1)))) / 2
            require(coeff == factored and coeff > 0, "Walsh coefficient")
            if selected:
                j = max(selected)
                period = n >> j
                integral = 0
                for x, row in enumerate(digits):
                    lower = (-1) ** sum(row[i] for i in selected[:-1])
                    triangle = min(x % period, period - x % period)
                    require(integral == lower * triangle, "triangular primitive")
                    integral += sign(row)
                require(integral == 0, "zero mean")
    print("Walsh digit identities and triangular primitives checked through seven bits.")


def verify_prefixes():
    """Compare pair counts with the sum of exact fibers, including index zero."""
    for bits in product((False, True), repeat=7):
        S = [a for a, chosen in enumerate(bits, 1) if chosen]
        weights = [2 * a + 3 * b for a in S for b in S]
        fibers = Counter(weights)
        running = 0
        for n in range(36):
            running += fibers[n]
            truncated = [a for a in S if a <= n]
            expected = sum(2 * a + 3 * b <= n for a in truncated for b in truncated)
            require(running == expected, "truncation or ordered-pair convention")
    print("All 128 subsets of {1,...,7} checked at thresholds 0 through 35.")


if __name__ == "__main__":
    verify_exponents()
    total = sum(verify_slots(k) for k in range(1, 9))
    print(f"Exact dyadic Fourier tests on {total} reflected slots through Q = 256.")
    verify_walsh()
    verify_prefixes()
