"""Integer certificate for multinacci entropy curvature. Python 3.9+.

Run this file with no arguments. It checks the finite intervals in the
paper, the scalar tail bounds, and a separate enumeration of small words.
Every comparison uses integers or fractions.Fraction.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

# Each row is (d, number of levels, log2 of mesh denominator, expected margin).
CASES = [(1, 5, 13, 5620070200), (2, 4, 11, 1163009876), (3, 3, 10, 4537956)]
S = 1 << 16


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def add(x, y):
    """Add homogeneous polynomials represented in increasing order of p."""
    require(len(x) == len(y), "different homogeneous degrees")
    return tuple(a + b for a, b in zip(x, y))


def shift(x, j, m):
    """Multiply x by p^j q^(m-j)."""
    return (0,) * j + x + (0,) * (m - j)


def tables(d, count):
    """Generate the endpoint tables. Cells are listed in row-major order."""
    m = d + 1
    zero = (0,) * (m + 2)
    layer = [(shift((1,), 1, m + 1), zero, zero, shift((1,), m, m + 1))]
    for k in range(count):
        yield layer
        if k == count - 1:
            break
        nxt = []
        for a, b, c, e in layer:
            r, s = add(a, b), add(c, e)
            nxt.append((shift(r, 0, m), shift(b, d, m),
                        shift(s, 0, m), shift(e, d, m)))
            nxt.append((shift(a, 1, m), shift(r, m, m),
                        shift(c, 1, m), shift(s, m, m)))
        layer = nxt


def signed_terms(layer):
    """Coefficients of x log x from cells, total, rows and columns."""
    freq = Counter()
    for a, b, c, e in layer:
        r, s = add(a, b), add(c, e)
        freq.update([a, b, c, e, add(r, s)])
        freq.subtract([r, s, add(a, c), add(b, e)])
    return [(x, f) for x, f in freq.items() if f and any(x)]


def log_floor(x, y):
    """Floor of S times the first four terms of 2 atanh((x-y)/(x+y))."""
    require(y <= x <= 2 * y and y > 0, "logarithm outside [1,2]")
    u, v = x - y, x + y
    a, b = u * u, v * v
    return (2 * S * u * (105*b**3 + 35*a*b*b + 21*a*a*b + 15*a**3)
            // (105 * v**7))


LOG2 = log_floor(2, 1)


def log_bounds(x, shift_bits):
    """Bounds for S log(x / 2^shift_bits). The truncation error is below 1/S."""
    k = x.bit_length() - 1
    z = log_floor(x, 1 << k)
    e = k - shift_bits
    return z + e*LOG2 + min(0, 2*e), z + 2 + e*LOG2 + max(0, 2*e)


def square(lo, hi):
    a, b = lo * lo, hi * hi
    return (0 if lo <= 0 <= hi else min(a, b)), max(a, b)


def multiply(a, b, x, y):
    ends = (a*x, a*y, b*x, b*y)
    return min(ends), max(ends)


def basis(n, a, T):
    """For p in [a/T,(a+1)/T], bound each monomial and scaled derivatives.

    The three pairs enclose T^n x, T^(n+1) v x', T^(n+2) v^2 x''
    for x = p^i q^(n-i).
    """
    b = a + 1
    u, w = T - b, T - a
    for i in range(n+1):
        lo = a**i * u**(n-i)
        hi = b**i * w**(n-i)
        r, s = i*T - n*b, i*T - n*a
        low, high = square(r, s)
        low -= i*w*w + (n-i)*b*b
        high -= i*u*u + (n-i)*a*a
        yield lo, hi, *multiply(lo, hi, r, s), *multiply(lo, hi, low, high)


def level_lower(terms, a, bits):
    """A lower bound for S T^2 v^2 D_k'' on one closed interval."""
    T = 1 << bits
    n = len(terms[0][0]) - 1
    atoms = list(basis(n, a, T))
    total = 0
    for coeff, f in terms:
        lo = hi = x = y = r = s = 0
        for i, c in enumerate(coeff):
            if c:
                L, H, X, Y, R, U = atoms[i]
                lo += c*L
                hi += c*H
                x += c*X
                y += c*Y
                r += c*R
                s += c*U
        # Shift the logarithm by n log 2. The signed coefficients cancel
        # the term v^2 x'' times any constant shared by all x in this level.
        log_lo = log_bounds(lo, n*(bits-1))[0]
        log_hi = log_bounds(hi, n*(bits-1))[1]
        t_min, t_max = multiply(r, s, log_lo, log_hi)
        sq_min, sq_max = square(x, y)
        # Python // is the floor even when f is negative.
        if f > 0:
            total += f*S*sq_min//hi + f*t_min
        else:
            total += f*S*sq_max//lo + f*t_max
    return total // (T**n)


def certify(d, count, bits, expected):
    T = 1 << bits
    layers = [signed_terms(layer) for layer in tables(d, count)]
    least = None
    for a in range(T//64, T//2):
        margin = 7*S*a*(T-a-1)//8
        for j, terms in enumerate(layers):
            margin += level_lower(terms, a, bits)
            require(margin > 0, (d, a, j, margin))
            least = margin if least is None else min(least, margin)
    require(least == expected, (d, least, expected))
    print(f"d={d}  intervals={31*T//64}  prefixes={count}  minimum={least}")


def tail(d, K, base):
    """Sum C_{d,k} * base^d * (2m)^(1-k) over k >= K."""
    m = d + 1
    x = Fraction(1, 2*m)
    a = K + 1
    s0 = 1/(1-x)
    s1 = x/(1-x)**2
    s2 = x*(1+x)/(1-x)**3
    c = (m*a + 1 + 5*d*d*a*a)*s0 + (m+10*d*d*a)*s1 + 5*d*d*s2
    return base**d * x**(K-1) * c / 4


def check_tails():
    require(Fraction(1, 4*3**9) < Fraction(1, S), "log tail")
    require(10*(LOG2+2) < 7*S, "log 2")
    for d, K, _, _ in CASES:
        small = tail(d, 1, Fraction(1, 64))
        rest = tail(d, K, Fraction(1, 4))
        require(small < Fraction(1, 5), (d, small))
        require(rest < Fraction(3, 40), (d, rest))
        print(f"d={d}  small-bias loss={small}  remaining loss={rest}")
    large = tail(4, 1, Fraction(1, 4))
    require(large < Fraction(33, 80), large)
    print(f"d>=4  remaining loss at d=4 is {large}")


def convolution(a, b):
    result = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                result[i+j] += x*y
    return result


def enumerate_words(d, count):
    """Cross-check all endpoint masses as polynomials by rewriting words."""
    m = d + 1
    left, right = "0" + "1"*m, "1" + "0"*m
    predicted = {m*(k+1)+1: Counter(layer)
                 for k, layer in enumerate(tables(d, count))}
    for n in range(2, max(predicted)+1):
        classes = {}
        for word in product("01", repeat=n):
            u = "".join(word)
            while left in u:
                u = u.replace(left, right)
            if u not in classes:
                classes[u] = [[0]*(n+1) for _ in range(4)]
            cell = 2*(word[0] == "0") + (word[-1] == "1")
            classes[u][cell][word.count("1")] += 1
        actual = Counter()
        for table in classes.values():
            a, b, c, e = table
            if convolution(a, e) != convolution(b, c):
                actual[tuple(map(tuple, table))] += 1
        require(actual == predicted.get(n, Counter()), (d, n))
    print(f"m={m}  endpoint tables match through n={max(predicted)}")


if __name__ == "__main__":
    check_tails()
    for case in CASES:
        enumerate_words(*case[:2])
        certify(*case)
    print("All checks passed.")
