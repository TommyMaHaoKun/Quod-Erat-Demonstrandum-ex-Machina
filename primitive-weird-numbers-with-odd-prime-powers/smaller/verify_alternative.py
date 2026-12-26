"""A second primitive weird number divisible by an odd cube.

Run with Python 3.9 or later. The first odd prime after the three-prime
core is cubed. Every primality test below is deterministic.

Author: GPT 6.3 Astra
"""

from math import gcd, isqrt, prod

Z = 157521680413797391
P = 1654205320025768091914029524827417
Q = 12408247702833677225127723998225925267180369598277
R = 3143781100586912867708744659449418261824599266719662231799540830434035243868304380118743932796403713
POWERS = ((2, 13), (36979, 1), (41729, 1), (99689, 1), (Z, 3), (P, 1), (Q, 1), (R, 1))

# Each row specifies the prime n, a base of exact order n - 1 modulo n,
# and the complete prime factorization of n - 1. Leaves use trial division.
CERTIFICATES = (
    (36979, 3, ((2, 1), (3, 1), (6163, 1))),
    (41729, 3, ((2, 8), (163, 1))),
    (99689, 3, ((2, 3), (17, 1), (733, 1))),
    (25169, 3, ((2, 4), (11, 2), (13, 1))),
    (56081, 3, ((2, 4), (5, 1), (701, 1))),
    (12225659, 2, ((2, 1), (109, 1), (56081, 1))),
    (208618645177, 10, ((2, 3), (3, 3), (79, 1), (12225659, 1))),
    (157521680413797391, 15, ((2, 1), (3, 1), (5, 1), (25169, 1), (208618645177, 1))),
    (63929, 3, ((2, 3), (61, 1), (131, 1))),
    (11368267, 3, ((2, 1), (3, 1), (7, 1), (13, 1), (47, 1), (443, 1))),
    (57462523141, 10, ((2, 2), (3, 1), (5, 1), (11, 1), (17, 2), (419, 1), (719, 1))),
    (269590176014629741185467653981, 6, ((2, 2), (3, 1), (5, 1), (11, 1), (9781, 1), (63929, 1), (11368267, 1), (57462523141, 1))),
    (1654205320025768091914029524827417, 3, ((2, 3), (13, 1), (59, 1), (269590176014629741185467653981, 1))),
    (6408823, 3, ((2, 1), (3, 1), (7, 1), (331, 1), (461, 1))),
    (15647, 5, ((2, 1), (7823, 1))),
    (1986553, 5, ((2, 3), (3, 3), (17, 1), (541, 1))),
    (62167189583, 5, ((2, 1), (15647, 1), (1986553, 1))),
    (6850999, 3, ((2, 1), (3, 2), (7, 1), (11, 1), (4943, 1))),
    (4478647, 5, ((2, 1), (3, 1), (103, 1), (7247, 1))),
    (351311, 7, ((2, 1), (5, 1), (19, 1), (43, 2))),
    (12208759873, 13, ((2, 6), (3, 1), (181, 1), (351311, 1))),
    (316917894614688892477, 2, ((2, 2), (3, 2), (7, 1), (23, 1), (4478647, 1), (12208759873, 1))),
    (47766491939921457728762759507, 2, ((2, 1), (11, 1), (6850999, 1), (316917894614688892477, 1))),
    (12408247702833677225127723998225925267180369598277, 2, ((2, 2), (163, 1), (6408823, 1), (62167189583, 1), (47766491939921457728762759507, 1))),
    (28807, 11, ((2, 1), (3, 1), (4801, 1))),
    (346627, 5, ((2, 1), (3, 3), (7, 2), (131, 1))),
    (105270619901, 7, ((2, 2), (5, 2), (3037, 1), (346627, 1))),
    (62451938213770075559, 7, ((2, 1), (7, 1), (1471, 1), (28807, 1), (105270619901, 1))),
    (142168183263131242746659381602363, 2, ((2, 1), (3, 2), (11, 1), (433, 1), (4391, 1), (6047, 1), (62451938213770075559, 1))),
    (3143781100586912867708744659449418261824599266719662231799540830434035243868304380118743932796403713, 5, ((2, 209), (3, 1), (17, 2), (31, 1), (142168183263131242746659381602363, 1))),
)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_primes():
    known = set()

    def certified(n):
        if n < 10000:
            return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))
        return n in known

    for n, a, factors in CERTIFICATES:
        require(n > 2 and 1 < a < n, f"Certificate at {n}")
        require(all(e > 0 and certified(p) for p, e in factors), f"Predecessors at {n}")
        require(prod(p**e for p, e in factors) == n - 1, f"Factorization at {n}")
        require(pow(a, n - 1, n) == 1, f"Full power at {n}")
        for p, _ in factors:
            require(pow(a, (n - 1) // p, n) != 1, f"Order check at {n} for {p}")
        known.add(n)
    require(all(certified(p) and e > 0 for p, e in POWERS), "Final prime list")
    require(len(set(p for p, e in POWERS)) == len(POWERS), "Distinct primes")


def verify():
    verify_primes()
    n = prod(p**e for p, e in POWERS)
    require(n > 0 and Z % 2 == 1 and n % (Z**3) == 0, "Odd cube")
    u = 36979
    b = 2**13 * u * 41729 * 99689
    s = 16383 * (u+1) * 41730 * 99690
    require(s == 2*b - 16, "Core deficit")
    t = s * (1 + Z + Z**2 + Z**3)
    direct_excess = t * (P+1) * (Q+1) * (R+1) - 2*n
    a, w = u * Z**2 * P * Q, u * Z
    g = t*(P+1) + Q*(t + P*(s*(1+Z) + 16383*Z**2))
    h = s + 16383*Z
    unit = 10**119
    require(0 < g + R*h < 166*unit < direct_excess < 179*unit < 183*unit
            < min(a, R*w) < n//R, "Bounds in the proof")
    require(w < min(P, Q, Z**2), "Second cutoff")
    require(max(p**k for p, k in POWERS) == R, "Largest prime power")
    divisors = [1]
    for p, e in POWERS:
        divisors = [d * p**k for d in divisors for k in range(e + 1)]
    require(len(divisors) == len(set(divisors)) == 3584, "Distinct divisors")
    sigma = sum(divisors)
    excess = sigma - 2*n
    require(direct_excess == excess, "Excess agreement")
    require(sum(1 for d in divisors if d <= excess) == 1708, "Number of small divisors")
    small = sum(d for d in divisors if d <= excess)
    require(0 < small < excess, "Divisor-sum gap")
    require(gcd(*(d for d in divisors if d >= excess)) == 1, "Large-divisor gcd")
    for p, _ in POWERS:
        m = n // p
        require(sum(d for d in divisors if m % d == 0) < 2*m, f"Deficiency after removing {p}")
    print(f"Verified {len(CERTIFICATES)} Lucas certificates.")
    print(f"Verified all {len(divisors)} divisors and all {len(POWERS)} prime quotients.")
    print(f"N = {n} ({len(str(n))} digits)")
    print(f"Excess = {excess}")
    print(f"Small-divisor sum = {small}")


if __name__ == "__main__":
    verify()
