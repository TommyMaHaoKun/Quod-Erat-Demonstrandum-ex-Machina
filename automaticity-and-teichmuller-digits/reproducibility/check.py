"""Exact finite checks for the Witt digits of 2 and the column ranks.

Python 3.9 or later, standard library only. Run with assertions enabled.
"""

from hashlib import sha256

# The table sends a residue to its Gaussian integer lift under i = 2 (mod 5).
LIFTS = ((0, 0), (1, 0), (0, 1), (0, -1), (-1, 0))
SOURCE = (2, 4, 3, 0, 4, 2, 4, 4, 1, 2, 2, 4, 0, 3, 4)
WIDTHS = (25, 125, 625, 3125)
PARAMETERS = (1, 2, 3, 5, 9, 17)


def gaussian_digits(length):
    """Carry at step n is (a + bi)/(u + vi), where u + vi = (2 + i)^n."""
    a, b, u, v = 2, 0, 1, 0
    digits = bytearray()
    for n in range(length):
        # The denominator reduces to 4^n, which equals its own inverse mod 5.
        residue = ((a + 2 * b) * (-1 if n % 2 else 1)) % 5
        digits.append(residue)
        r, s = LIFTS[residue]
        a, b = a - r * u + s * v, b - r * v - s * u
        # Divide the numerator by (2 - i) and multiply the denominator
        # by (2 + i). Together these divide the new carry by 5.
        a, b = 2 * a - b, a + 2 * b
        assert a % 5 == b % 5 == 0
        a, b = a // 5, b // 5
        u, v = 2 * u - v, u + 2 * v
    return bytes(digits)


def check_sum(digits):
    """Verify the entire lifted sum independently modulo 5^length."""
    size = len(digits)
    modulus = 5**size
    z, k = 2, 1
    while k < size:
        k = min(2 * k, size)
        m = 5**k
        # (X (3 + X^2))^2 + 4 = (1 + X^2)^2 (4 + X^2)
        z = (z * (3 + z * z)) % m
        z = (z + (z % 2) * m) // 2
    assert z % 5 == 2 and (z * z + 1) % modulus == 0
    real, imag = 0, 0
    for digit in reversed(digits):
        r, s = LIFTS[digit]
        real, imag = 5 * real + r, 5 * imag + s
    assert (real + z * imag) % modulus == 2
    assert (real - z * imag) % 5 == 3


def ghost_digits(size):
    """Compute Witt coordinates from the constant ghost sequence 2.

    At step n, the j-th entry stores x_j^(5^(n-j)) mod 5^(size-j).
    The numerator for x_n is therefore correct modulo 5^size.
    """
    moduli = [5 ** (size - j) for j in range(size)]
    powers, residues = [], []
    for n in range(size):
        total = 0
        for j in reversed(range(n)):
            powers[j] = pow(powers[j], 5, moduli[j])
            total = 5 * total + powers[j]
        q, r = divmod(2 - total, 5**n)
        assert r == 0
        powers.append(q % moduli[n])
        residues.append(q % 5)
    return bytes(residues)


def rank_lower_bound(digits, width, m):
    """Column reduction modulo 1009 gives a lower bound over Q."""
    prime = 1009
    height = m
    pivots = {}
    for r in range(width):
        # Splitting a Gaussian coordinate into two rational coordinates
        # preserves rational rank exactly.
        x = [1] + [t for u in range(height) for t in LIFTS[digits[u * width + r]]]
        for i in range(len(x)):
            value = x[i] % prime
            if value == 0:
                continue
            if i in pivots:
                x = [(a - value * b) % prime for a, b in zip(x, pivots[i])]
            else:
                inverse = pow(value, -1, prime)
                pivots[i] = [(a * inverse) % prime for a in x]
                break
        if len(pivots) == 2 * height + 1:
            break
    return len(pivots)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    digits = gaussian_digits(max(WIDTHS) * max(PARAMETERS))
    assert tuple(digits[:len(SOURCE)]) == SOURCE
    check_sum(digits)
    assert ghost_digits(256) == digits[:256]
    print("Source prefix agrees for 15 digits")
    print("Ghost components agree for 256 digits")
    print(f"Teichmuller sum verified modulo 5^{len(digits)}")
    print(f"SHA-256 of consecutive residue bytes {sha256(digits).hexdigest()}")
    print("N       m   rank_mod_1009   lower_bound   maximum")
    for width in WIDTHS:
        for m in PARAMETERS:
            lower = rank_lower_bound(digits, width, m)
            maximum = min(2 * m + 1, width)
            assert lower >= m + 1 and lower == maximum
            print(f"{width:4}   {m:3}        {lower:3}           {m+1:3}         {maximum:3}")


if __name__ == "__main__":
    main()
