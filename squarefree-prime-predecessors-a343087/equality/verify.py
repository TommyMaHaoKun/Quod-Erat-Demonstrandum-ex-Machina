"""Verify equality in OEIS A343087 at indices 305 through 512.

Run "python verify.py witnesses.tsv". The first line contains the column
names n, last_prime, base separated by tabs. Each subsequent line supplies
n, q, a for p = 1 + q times the product of the first n-1 primes. The script
also accepts a directory of headerless n.tsv files, one per index.

It checks Lucas certificates and the exact bounds p-1 < (2n+1)! <= D[2n].
Python 3.9+ suffices. Pass --python to disable optional python-flint.
"""

import argparse
from bisect import bisect_right
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path

FIRST, LAST = 305, 512


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime_by_division(x):
    if x < 2 or x % 2 == 0:
        return x == 2
    return all(x % d for d in range(3, isqrt(x) + 1, 2))


def thresholds():
    """Scan integers and strip square roots to recognize p^(2^j)."""
    primes, slots, seen = [], [], set()
    x = 1
    while len(slots) < 2 * LAST:
        x += 1
        if prime_by_division(x):
            primes.append(x)
            seen.add(x)
        t = x
        while isqrt(t) ** 2 == t:
            t = isqrt(t)
        if t in seen:
            slots.append(x)

    # Confirm every rank by counting all prime bases over iterated roots.
    D = [1]
    for i, x in enumerate(slots, 1):
        count, t = 0, x
        while t >= 2:
            count += bisect_right(primes, t)
            t = isqrt(t)
        require(count == i, f"power rank {i}, got {count} at {x}")
        D.append(D[-1] * x)
    require(len(primes) >= LAST, "short prime prefix")
    return primes, D


def read_rows(path):
    def parse(line, source):
        fields = line.split("\t")
        require(len(fields) == 3 and all(s.isascii() and s.isdecimal() for s in fields),
                f"{source}: expected three unsigned decimal fields")
        return tuple(map(int, fields))

    rows = {}
    if path.is_dir():
        for n in range(FIRST, LAST + 1):
            name = path / f"{n}.tsv"
            lines = name.read_text(encoding="utf-8-sig").splitlines()
            require(len(lines) == 1, f"{name}: expected one row")
            index, q, a = parse(lines[0], name)
            require(index == n, f"{name}: index {index}, expected {n}")
            rows[n] = q, a
    else:
        for line_no, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            if line_no == 1 and line in {"n\tlast_prime\tbase", "n\tq\ta"}:
                continue
            n, q, a = parse(line, f"{path}:{line_no}")
            require(n not in rows, f"duplicate index {n}")
            rows[n] = q, a
    require(sorted(rows) == list(range(FIRST, LAST + 1)), "incomplete or extraneous indices")
    return rows


def order_certificate(n, factors, a, modulus, integer):
    """Compute all a^((p-1)/r) mod p by splitting products of prime factors."""
    p = integer(modulus)
    require(1 < a < modulus, f"n={n}: invalid Lucas base")
    root = integer(a)
    require(pow(root, p - 1, p) == 1, f"n={n}: failed full exponent test")

    def descend(rs, value):
        if len(rs) == 1:
            r = rs[0]
            require(gcd(int(value) - 1, modulus) == 1,
                    f"n={n}: failed order test for r={r}")
            return 1
        left, right = rs[:len(rs) // 2], rs[len(rs) // 2:]
        # Each child's exponent contains exactly the factors outside that child.
        x = pow(value, prod(right), p)
        y = pow(value, prod(left), p)
        return descend(left, x) + descend(right, y)

    return descend(factors, root)


def verify_row(n, q, a, primes, D, integer):
    require(prime_by_division(q), f"n={n}: q={q} is not prime")
    factors = primes[:n-1] + [q]
    require(len(set(factors)) == n, f"n={n}: repeated prime factor")
    predecessor = prod(factors)
    lower = factorial(2*n + 1)
    require(predecessor < D[2*n], f"n={n}: D threshold failed")
    require(predecessor < lower <= D[2*n], f"n={n}: factorial cross-check failed")
    leaves = order_certificate(n, factors, a, predecessor + 1, integer)
    require(leaves == n, f"n={n}: wrong number of cofactor tests")
    return leaves, (D[2*n] // predecessor).bit_length() - 1, (
        lower // predecessor).bit_length() - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?",
                        default=Path(__file__).with_name("witnesses.tsv"),
                        help="certificate directory or one TSV file")
    parser.add_argument("--python", action="store_true", help="disable python-flint")
    args = parser.parse_args()
    integer = int
    if not args.python:
        try:
            from flint import fmpz
        except ImportError:
            pass
        else:
            integer = fmpz
    rows = read_rows(args.path)
    primes, D = thresholds()
    digest = sha256()
    tests = 0
    d_gaps, factorial_gaps = [], []
    for n, (q, a) in sorted(rows.items()):
        digest.update(f"{n}\t{q}\t{a}\n".encode("ascii"))
        count, d_gap, f_gap = verify_row(n, q, a, primes, D, integer)
        tests += count
        d_gaps.append((d_gap, n))
        factorial_gaps.append((f_gap, n))
        if n % 32 == 0:
            print(f"Checked through n={n}", flush=True)
    print(f"Canonical TSV SHA-256 {digest.hexdigest()}")
    print(f"Rows {len(rows)}, full exponent checks {len(rows)}, cofactor checks {tests}")
    d, i = min(d_gaps)
    f, j = min(factorial_gaps)
    print(f"Minimum floor(log2(D[2n]/(p-1))) {d} at n={i}")
    print(f"Minimum floor(log2((2n+1)!/(p-1))) {f} at n={j}")
    print(f"Verified equality of the two minima for every {FIRST} <= n <= {LAST}.")


if __name__ == "__main__":
    main()
