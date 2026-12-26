"""Finite checks for the phase encoding, sign perturbation and row relation.

Use python-flint for certified real balls and SymPy for exact polynomial arithmetic.
Each check is a separate small example of a step in the proof.
"""
from flint import arb, ctx
from sympy import Matrix, Poly, Rational, Symbol, expand, factorial, prod

X = Symbol("X")
t = Symbol("t")


def phase_case(a, z, d, C, H):
    """Use the exponents of Lemma 2, including signed lower digits."""
    m = (1, a, *z)
    L = len(m)
    s = d + 3
    A = s * (L + 1)
    B = A + s * L + 1
    J = 10 + 6 * C * d * 2 ** (d - 1)
    j = 100 * J
    r = j**s
    k = [0] * (L + 1)
    k[L] = 1
    for i in range(L - 1, -1, -1):
        k[i] = r * k[i + 1] + m[i]

    # Enough precision even before the large multiples of pi are subtracted.
    ctx.dps = B * len(str(j)) + 60
    pi = arb.pi()
    n = int((pi * j**A * k[0] + arb(1) / 2).floor().unique_fmpz())
    assert j <= n <= j**B

    theta = [n * (arb(1) / j ** (A + s * i)).atan() for i in range(L + 1)]
    v = [r * (2 * x).sin() / 2 for x in theta[1:]]
    for i, y in enumerate(v):
        assert abs(y - pi * m[i]) <= arb(3) / j ** (s - 1)
        assert int((y / pi + arb(1) / 2).floor().unique_fmpz()) == m[i]
    common = ((v[0] - 3) ** 2 + H(*v) ** 2
              + j ** (2 * (s - 1)) * sum(x.sin() ** 2 for x in theta)
              + (arb(n) / j**B) ** 2 + (arb(J) / j) ** 2)
    score = common + (v[1] - a * v[0]) ** 2
    wrong = common + (v[1] - (a + 1) * v[0]) ** 2
    assert score < arb(1) / 4
    assert wrong > arb(1) / 4
    print(f"a={a}, z={z}, j={j}, n has {len(str(n))} digits, G={score.str(12)}")


def check_phase():
    for z in (-7, -1, 0, 1, 11):
        phase_case(z*z, (z,), 2, 2, lambda y, a, z: z*z - y*a)
    for z, w in ((-3, 1), (4, -5), (-5, -2)):
        phase_case((z+w)**2, (z, w), 2, 5,
                   lambda y, a, z, w: (z+w)**2 - y*a)
    phase_case(27, (3,), 3, 2, lambda y, a, z: z**3 - y*y*a)


def check_sign():
    """Exercise both directions of the polynomial perturbation with exact roots."""
    count = 0
    for n in range(1, 6):
        M = 2
        m = M*n
        F = prod(X-h for h in range(1, m+1))
        W = 1000**n * factorial(n)**(2*M)
        U = 2**(2*m+2) * W**4
        for a in (0, 1, m, m+1):
            # T is odd on integers and negative exactly at j=a.
            T = 2*(X-a)**2 - 1
            P = Poly((1+a*a)*U*F**2 - T, X)
            expect = 2*m - 2 * (1 <= a <= m)
            assert P.count_roots() == expect
            assert all(P.eval(Rational(2*h+1, 2)) > 0 for h in range(m+1))
            if 1 <= a <= m:
                assert P.diff().eval(a)**2 < P.eval(a) * P.diff().diff().eval(a)
            count += 1
    print(f"Exact perturbation checks: {count}")


def check_rows():
    """Produce a polynomial relation using forward rows of a sample system."""
    Q = Matrix([[X-t-1, 0], [0, X**2+1]])
    L = Matrix([[1, 1]])
    rows = [L]
    for _ in range(3):
        rows.append((rows[-1].subs(t, t+1)*Q).applyfunc(expand))
    # The first three rows generate (X^2+1,0) over Z[t,X].
    b, f = X**2+1, X-t-1
    unit = ((f-1 + b)*(rows[1]-b*rows[0]) - (rows[2]-b*b*rows[0])).applyfunc(expand)
    assert unit == Matrix([[b, 0]])
    # An explicit monic relation follows by eliminating f-b and b.
    d = f-b
    c1 = f*f + f*b + b*b - 3*(f+b) + 2
    rhs = b**3*rows[0] + c1*(rows[1]-b*rows[0]) + (2-3*b)*unit
    assert (rhs-rows[3]).applyfunc(expand) == Matrix([[0, 0]])
    assert Poly(c1, X, t, domain="ZZ")
    print("Exact polynomial row relation: passed")


if __name__ == "__main__":
    check_phase()
    check_sign()
    check_rows()
