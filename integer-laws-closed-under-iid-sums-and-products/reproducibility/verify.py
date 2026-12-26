"""Compute the dyadic laws and check both closure rules in exact arithmetic."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from operator import add, mul


def depth(p):
    d = p.denominator.bit_length() - 1
    if not 0 < p < 1 or p.denominator != 1 << d:
        raise ValueError("Expected a dyadic mass strictly between zero and one")
    return d


def predecessor(p):
    """Return the unique predecessor and its operation, or None for a seed."""
    d = depth(p)
    if d % 2:
        return None
    root = 1 << (d // 2)
    m = p.numerator
    a, b = isqrt(m), isqrt(p.denominator - m)
    in_sum = a * a == m
    in_product = b * b == p.denominator - m
    if in_sum and in_product:
        raise ArithmeticError("Ambiguous inverse")
    if in_sum:
        return Q(a, root), add
    if in_product:
        return 1 - Q(b, root), mul
    return None


@lru_cache(maxsize=None)
def mass(p, k):
    """The atom of mu_p at k, using inverse recursion and the divisor formula."""
    parent = predecessor(p)
    if k < 0:
        return Q(0)
    if k == 0:
        return p
    if parent is None:
        return p * (1 - p) ** k
    q, op = parent
    if op is add:
        return sum(mass(q, i) * mass(q, k - i) for i in range(k + 1))
    return sum(mass(q, i) * mass(q, k // i) for i in range(1, k + 1) if k % i == 0)


def collapsed(p, cap):
    """Exact law of min(X, cap). The last entry holds the entire upper tail."""
    v = [mass(p, i) for i in range(cap)]
    v.append(1 - sum(v))
    if min(v) <= 0 or sum(v) != 1 or v[0] != p:
        raise ArithmeticError(f"Invalid law at {p}")
    return v


def forward(v, op):
    """Direct pushforward on the finite set 0,...,cap, including its tail atom."""
    cap = len(v) - 1
    result = [Q(0)] * (cap + 1)
    for i, a in enumerate(v):
        for j, b in enumerate(v):
            result[min(op(i, j), cap)] += a * b
    return result


def verify(max_depth=7, cap=24):
    roots = {Q(m, 1 << d) for d in range(1, max_depth + 1)
             for m in range(1, 1 << d, 2)}
    layer = {Q(1, 2)}
    for _ in range(6):
        roots.update(layer)
        layer = {q for p in layer for q in (p * p, 1 - (1 - p) ** 2)}
    count = 0
    for p in sorted(roots):
        v = collapsed(p, cap)
        for op, q in [(add, p * p), (mul, 1 - (1 - p) ** 2)]:
            if depth(q) != 2 * depth(p) or predecessor(q) != (p, op):
                raise ArithmeticError(f"Inversion failed at {p} under {op.__name__}")
            if forward(v, op) != collapsed(q, cap):
                raise ArithmeticError(f"Pushforward failed at {p} under {op.__name__}")
            count += 1

    a = collapsed(Q(3, 4), cap)
    if not 19 * a[19] * a[0] < a[1] * a[18]:
        raise ArithmeticError("Expected the geometric product to violate the GNBC criterion")
    print(f"Passed {count} exact pushforward checks at {len(roots)} masses, cap {cap}.")
    print("Confirmed the GNBC obstruction for the geometric product at prime 19.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mass", type=Q, help="print one law, for example 7/16")
    parser.add_argument("--through", type=int, default=8, help="last individual atom to print")
    args = parser.parse_args()
    if args.mass is None:
        verify()
    else:
        if args.through < 0:
            parser.error("Expected a nonnegative final index")
        v = collapsed(args.mass, args.through + 1)
        for k, atom in enumerate(v[:-1]):
            print(k, atom)
        print(f">{args.through}", v[-1])
