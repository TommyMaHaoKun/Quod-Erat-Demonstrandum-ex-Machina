"""Exact finite check for Sun's two Legendre-symbol conjectures.

Run with Python 3.9 or newer. The two methods enumerate the same prime
intervals independently and compare the first witness of every sign pattern.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from struct import pack

CUTOFF = 1 << 20
PATTERNS = ((-1, -1), (-1, 1), (1, -1), (1, 1))
MISSING = {
    (-1, -1): [6, 7, 13, 15, 19, 20, 21, 33],
    (-1, 1): [6, 9, 10, 14, 47],
    (1, -1): [7, 11, 13],
    (1, 1): [11, 17, 19, 20, 24, 35],
}


def ensure(condition, context):
    if not condition:
        raise RuntimeError(context)


def eratosthenes(limit):
    """All primes strictly below limit, by removing multiples."""
    sieve = bytearray([1]) * limit
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(range(p*p, limit, p)))
    return [p for p in range(2, limit) if sieve[p]]


def linear_sieve(limit):
    """All primes strictly below limit, by smallest prime factor."""
    primes = []
    composite = bytearray(limit)
    for k in range(2, limit):
        if not composite[k]:
            primes.append(k)
        for p in primes:
            if k*p >= limit:
                break
            composite[k*p] = 1
            if k % p == 0:
                break
    return primes


def euler_pair(n, p):
    # (-n/p)(2n/p) = (-2/p) for these primes.
    residue = pow(-n, (p-1)//2, p)
    ensure(residue in (1, p-1), (n, p, residue))
    a = 1 if residue == 1 else -1
    return a, a if p % 8 in (1, 3) else -a


def jacobi(x, y):
    """Binary Jacobi algorithm, using quadratic reciprocity."""
    x %= y
    sign = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if y % 8 in (3, 5):
                sign = -sign
        if (x % 4, y % 4) == (3, 3):
            sign = -sign
        x, y = y % x, x
    return sign if y == 1 else 0


def reciprocity_pair(n, p):
    return jacobi(-n, p), jacobi(2*n, p)


def verify(primes, pair):
    missing = {s: [] for s in PATTERNS}
    digest = sha256()
    largest_scan = (0, 0)
    for n in range(6, CUTOFF):
        square = isqrt(2*n)**2 == 2*n
        want = 2 if square else 4
        first = {}
        start = j = bisect_right(primes, n)
        while len(first) < want and j < len(primes) and primes[j] < 2*n:
            p = primes[j]
            j += 1
            pattern = pair(n, p)
            ensure(pattern in PATTERNS, (n, p, pattern))
            ensure(not square or pattern[1] == 1, (n, p, pattern))
            first.setdefault(pattern, p)
        if len(first) != want:
            # Every prime in the interval has now been examined.
            ensure(j == len(primes) or primes[j] >= 2*n, (n, j))
            for s in PATTERNS:
                if (not square or s[1] == 1) and s not in first:
                    missing[s].append(n)
        ensure(n <= 6 or any(a == -1 for a, b in first), ("first", n))
        ensure(any(b == 1 for a, b in first), ("second", n))
        largest_scan = max(largest_scan, (j-start, n))
        digest.update(pack("<5I", n, *(first.get(s, 0) for s in PATTERNS)))
    ensure(missing == MISSING, missing)
    return digest.hexdigest(), largest_scan


def check_constants():
    # Normalized endpoint error and the residual coefficient after subtraction.
    error = (Q(1, 6) + Q(3, 13)) * Q(5, 2) + 4 * (
        Q(21, 20*24) + Q(1, 12*13) + Q(6, 13**2)
    )
    ensure(error < Q(7, 5), error)
    residual = Q(20, 21) - Q(7, 2) * Q(14**2, 1024)
    ensure(residual > Q(1, 4), residual)
    print("Endpoint coefficient bound", error, "< 7/5")
    print("Residual coefficient bound", residual, "> 1/4")


if __name__ == "__main__":
    check_constants()
    one = verify(eratosthenes(2*CUTOFF), euler_pair)
    print("Eratosthenes with Euler's criterion", one, flush=True)
    two = verify(linear_sieve(2*CUTOFF), reciprocity_pair)
    print("Linear sieve with reciprocity", two)
    ensure(one == two, (one, two))
    print("Verified inputs", 6, "through", CUTOFF-1)
    for s in PATTERNS:
        print("Missing admissible pattern", s, "at", MISSING[s])
