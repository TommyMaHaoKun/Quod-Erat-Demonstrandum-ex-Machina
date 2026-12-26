"""Check finite prime witnesses for A343087 and the comparison exponents.

Python 3.9 or newer. python-flint is optional.
"""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path

try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int


def require(condition, label):
    if not condition:
        raise ValueError(label)


def check_parameters():
    """The inequalities used in the proof of Lemma 3, in exact arithmetic."""
    theta, kappa, bands = F(1, 5), F(1, 6), 280
    C, D, E, A0 = 2, 4, 21, 23
    require(0 < kappa < min(theta, (1 - 2*theta)/3), "band spacing")
    require(E > 2*D + 2*C + 8 and A0 > E + 1, "moment exponents")
    require(bands*kappa >= 2*E + 2, "band count")
    require(theta + 2*kappa - kappa*bands <= -2*E - 1, "moment decay")
    require(2 - D < -F(3, 2), "dyadic and Fourier losses")
    require(281 + 1 == bands + 2 <= 305, "join of finite and asymptotic ranges")


def is_prime_small(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def check_lucas(factors, base):
    """Check that base has order p-1 modulo p=1+prod(factors)."""
    p = Integer(1 + prod(factors))
    base = Integer(base)
    require(pow(base, p-1, p) == 1, "base is not a unit of the required order")

    def check_tree(power, group):
        if len(group) == 1:
            require(power != 1, "order divides (p-1)/q for a predecessor prime q")
            return
        i = len(group) // 2
        left, right = group[:i], group[i:]
        check_tree(pow(power, prod(right), p), left)
        check_tree(pow(power, prod(left), p), right)

    check_tree(base, factors)


def main():
    check_parameters()
    data = Path(__file__).with_name("witnesses.tsv").read_text(encoding="ascii")
    header, *rows = data.splitlines()
    require(header == "n\tlast_prime\tbase" and len(rows) == 281, "table structure")
    prefix = []
    next_candidate = 2
    for i, row in enumerate(rows, 1):
        n, q, base = map(int, row.split())
        require(i == n and len(prefix) == n-1, "index")
        require(is_prime_small(q) and q not in prefix, "last prime")
        check_lucas(prefix + [q], base)
        while not is_prime_small(next_candidate):
            next_candidate += 1
        prefix.append(next_candidate)
        next_candidate += 1
    print("Checked 281 Lucas certificates and the comparison exponents.")


if __name__ == "__main__":
    main()
