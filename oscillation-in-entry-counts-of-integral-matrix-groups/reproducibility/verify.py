"""Finite, exact checks for the constructions in paper.tex. Python 3.8 or later."""

from collections import defaultdict
from itertools import product
from math import isqrt
from random import Random

if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")


def multiply(a, b):
    columns = tuple(zip(*b))
    return tuple(tuple(sum(u*v for u, v in zip(row, col)) for col in columns)
                 for row in a)


def ht(a):
    return max(abs(x) for row in a for x in row)


def sparse(n):
    """Exact f at the small indices reached in these tests."""
    k = 2
    while k < n:
        k **= 8
    return 1 << (2*k*k) if n == k else 0


def central_coordinate(word):
    """Letters ±1, ±2, ±3, ±4 represent a,b,t,z and their inverses."""
    shift = 0
    central = 0
    u, v = defaultdict(int), defaultdict(int)
    for g in word:
        sign = 1 if g > 0 else -1
        if abs(g) == 1:
            u[shift] += sign
        elif abs(g) == 2:
            central += sign * sum(val*sparse(i-shift) for i, val in u.items())
            v[shift] += sign
        elif abs(g) == 3:
            shift += sign
        else:
            assert abs(g) == 4
            central += sign
    return shift, {i: a for i, a in u.items() if a}, {i: a for i, a in v.items() if a}, central


def inverse(w):
    return tuple(-s for s in reversed(w))


def check_center():
    def shifted(i, g):
        pre = (3 if i >= 0 else -3,) * abs(i)
        return pre + (g,) + inverse(pre)

    for i, j in product(range(-7, 8), repeat=2):
        a, b = shifted(i, 1), shifted(j, 2)
        commutator = a + b + inverse(a) + inverse(b)
        assert central_coordinate(commutator) == (0, {}, {}, sparse(i-j))
    for n in (2, 256):
        a = shifted(n, 1)
        w = a + (2,) + inverse(a) + (-2,)
        assert len(w) == 4*n+4
        assert central_coordinate(inverse(w)) == (0, {}, {}, -(1 << (2*n*n)))
    print("Central model: 225 commutators and both initial sparse powers passed.")


LETTERS = (-2, -1, 1, 2)
I2 = ((1, 0), (0, 1))


def generator(s, expansion):
    def c(t):
        return (expansion + 1) * (2*abs(t) - int(t > 0))

    a, b = c(s), c(-s)
    sign = 1 if s > 0 else -1
    return ((sign*a, -sign*(1+a*b)), (sign, -sign*b))


def check_words():
    for expansion in (2, 17, 6**16):
        mats = {s: generator(s, expansion) for s in LETTERS}
        for s in LETTERS:
            assert multiply(mats[s], mats[-s]) == I2
        seen = {I2}
        layer = [(0, I2)]
        for d in range(1, 9):
            layer = [(t, multiply(a, mats[t])) for s, a in layer
                     for t in LETTERS if s != -t]
            for _, a in layer:
                assert ht(a) >= expansion**d
                assert a not in seen
                seen.add(a)
        assert len(seen) == 1+sum(4*3**k for k in range(8))
    print(f"Free representation: {len(seen)} reduced words per scale at three scales.")


def concatenate(blocks):
    x, y = blocks[0]
    for a, b in blocks[1:]:
        left = {-w[-1] for w in (x, y) if w}
        right = {-w[0] for w in (a, b) if w}
        u = next(t for t in LETTERS if t not in left)
        v = next(t for t in LETTERS if t not in right and t != -u)
        x += (u, v) + a
        y += (u, v) + b
    for w in (x, y):
        assert all(a+b for a, b in zip(w, w[1:]))
    return x, y


def check_concatenations():
    def char(w):
        return sum((1 if t > 0 else -1)*abs(t) for t in w)

    def gap(pair):
        return char(pair[0]) - char(pair[1])

    outputs = 0
    for lengths in ((0, 1), (1, 0), (1, 1)):
        words = list(product(*(product(LETTERS, repeat=n) for n in lengths)))
        groups = defaultdict(list)
        for tup in product(words, repeat=2):
            groups[sum(map(gap, tup))].append(tup)
        seen = set()
        pairs = sum(len(v)**2 for v in groups.values())
        assert pairs*(4*max(map(lambda x: abs(gap(x)), words))+1) >= len(words)**4
        for family in groups.values():
            for first, second in product(family, repeat=2):
                blocks = first + tuple((inverse(x), inverse(y)) for x, y in second)
                ans = concatenate(blocks)
                assert gap(ans) == 0 and ans not in seen
                seen.add(ans)
        assert len(seen) == pairs
        outputs += len(seen)
    print(f"Diagonal connectors: {outputs} distinct outputs across three length pairs.")


def quadratic(x, e):
    n = len(x)+2
    a = [[int(i == j) for j in range(n)] for i in range(n)]
    for i, v in enumerate(x, 1):
        a[0][i] = 2*v
        a[i][-1] = v
    a[0][-1] = sum(t*t for t in x)+e
    return tuple(map(tuple, a))


def check_quadratic():
    rand = Random(220093)
    for m in range(3, 9):
        for _ in range(100):
            x, y = [[rand.randint(-1000, 1000) for _ in range(m)] for _ in range(2)]
            e, f = rand.randint(-10**6, 10**6), rand.randint(-10**6, 10**6)
            assert multiply(quadratic(x, e), quadratic(y, f)) == quadratic(
                [u+v for u, v in zip(x, y)], e+f)
            assert ht(quadratic(x, e)) == max(1, 2*max(map(abs, x)),
                                              abs(e+sum(u*u for u in x)))
    print("Quadratic block: 600 product and height identities passed.")


def shells(b, e):
    """Exact number of triples satisfying the two simultaneous entry bounds."""
    r = b//2
    if b-e < 0:
        return 0
    total = 0
    for x in range(min(r, isqrt(b-e))+1):
        for y in range(min(r, isqrt(b-e-x*x))+1):
            t = -e-x*x-y*y
            upper = min(r, isqrt(t+b))
            lower = 0 if t <= b else isqrt(t-b-1)+1
            k = 2*max(upper-lower+1, 0) - int(lower == 0)
            total += k * (1+(x > 0)) * (1+(y > 0))
    return total


def check_shells():
    for b in range(1, 10):
        r = b//2
        for e in range(-3*r*r-1, b+2):
            brute = sum(ht(quadratic(x, e)) <= b
                        for x in product(range(-r, r+1), repeat=3))
            assert shells(b, e) == brute
    print("Single-pair counts in dimension three")
    print(" B       shift 0       shift -(B/2)^2")
    for j in range(2, 12):
        b = 1 << j
        r = b//2
        zero, peak = shells(b, 0), shells(b, -r*r)
        assert (2*isqrt(b//3)+1)**3 <= zero <= (2*isqrt(b)+1)**3
        assert (r//3+1)**2 <= peak
        for x, y in product(range(r//3+1), repeat=2):
            z = isqrt(r*r-x*x-y*y)
            assert max(x, y, z) <= r and 0 <= r*r-x*x-y*y-z*z <= 2*r
        print(f"{b:4}   {zero:10}   {peak:15}")


if __name__ == "__main__":
    check_center()
    check_words()
    check_concatenations()
    check_quadratic()
    check_shells()
