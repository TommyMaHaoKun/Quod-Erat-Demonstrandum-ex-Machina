"""Exact first-failure test for P[t] = F(t, x) * P[t-1], t >= 2.

Use the exported symbols t, x and rational coefficients. No strings are parsed.
The return value None means every term has only real roots.
"""
from sympy import Matrix, Poly, QQ, Rational, ceiling, floor, oo, symbols

t, x = symbols("t x")


def real_rooted(expr):
    poly = Poly(expr, x, domain=QQ)
    if poly.is_zero:
        return False
    if poly.degree() == 0:
        return True
    free = poly.sqf_part()
    return free.count_roots(-oo, oo) == free.degree()


def projection(family):
    """Return a nonzero polynomial containing all possible changes in the test."""
    f = Poly(family, x, domain=QQ[t])
    if f.is_zero:
        raise ValueError("projection requires a nonzero family")
    d = f.degree()
    if d == 0:
        return Poly(f.LC(), t, domain=QQ)
    # Matrix for (A, B) -> A f + B f_x, deg A < d-1, deg B < d.
    cols = [f.as_expr()*x**i for i in range(d-1)]
    cols += [f.diff().as_expr()*x**i for i in range(d)]
    columns = [Poly(g, x, domain=QQ[t]) for g in cols]
    mat = Matrix(2*d-1, 2*d-1, lambda i, j: columns[j].nth(i))
    # The pivot columns and then independent rows give a maximal nonzero minor.
    # SymPy performs these reductions over the rational function field Q(t).
    _, pivots = mat.to_DM().to_field().rref()
    selected = mat[:, list(pivots)]
    _, rows = selected.T.to_DM().to_field().rref()
    minor = selected[list(rows), :].det(method="domain-ge")
    result = Poly(f.LC()*minor, t, domain=QQ)
    if result.is_zero:
        raise ArithmeticError("zero projection polynomial")
    return result


def samples(c):
    """Visit every integer root >= 2 and the first admissible integer of every cell."""
    times = {2}
    for (left, right), _ in c.intervals(eps=Rational(1, 4)):
        # A short closed interval [a,b] contains at most one integer.
        # These two candidates cover the root if integral and the first
        # integer strictly to its right in all cases.
        times.update(k for k in (int(ceiling(left)), int(floor(right))+1) if k >= 2)
    return sorted(times)


def first_failure(initial, family):
    """Give the first bad index, including the case of a zero polynomial."""
    if not real_rooted(initial):
        return 1
    f = Poly(family, x, domain=QQ[t])
    if f.is_zero:
        return 2
    for n in samples(projection(family)):
        if not real_rooted(f.as_expr().subs(t, n)):
            return n
    return None


def crossings(d, m):
    """Bidegree (m, d) example with m*d - m*(m+1)/2 isolated bad times."""
    if not 1 <= m <= d or d < 2:
        raise ValueError("require 1 <= m <= d and d >= 2")
    lines = [(2**i, -(2**(2*i))) for i in range(1, m+1)]
    lines += [(0, 2**((2*d+5)*j)) for j in range(1, d-m+1)]
    product = 1
    bad = set()
    for i, (s, b) in enumerate(lines):
        product *= x - (s*t + b)
        for a, c in lines[:i]:
            if a != s:
                q, r = divmod(c-b, s-a)
                if r or q < 2 or q % 2:
                    raise ArithmeticError("unexpected meeting time")
                bad.add(q)
    return (200*d**4 * product + product.diff(x, 2)).expand(), bad


def self_test():
    cases = [
        (1, 0, 2),
        (0, 1, 1),
        (x**2+1, t*x, 1),
        (x**2, (t-6)*(x-1)**2, 6),
        (1, (x-t)**2*(x+1), None),
        (1, (t-3)*x**2 + 1, 4),
        (1, (t-3)**2*x + t, None),
        (x+1, (x**2 + t-2**90)**2, 2**90+1),
        (1, (2*t-7)**2-1, 3),
        (1, (t-2)*x**2 - x + 1, 3),
        (1, -3, None),
        (1, t**2 + x**2 - t**2, None),
    ]
    for p, f, expected in cases:
        got = first_failure(p, f)
        if got != expected:
            raise ArithmeticError((p, f, got, expected))
    for d in range(2, 6):
        for m in range(1, d+1):
            f, bad = crossings(d, m)
            if len(bad) != m*d-m*(m+1)//2:
                raise ArithmeticError((d, m, bad))
            if first_failure(1, f) != min(bad):
                raise ArithmeticError("wrong first crossing")
            for k in bad:
                if real_rooted(f.subs(t, k)) or any(
                    not real_rooted(f.subs(t, j)) for j in (k-1, k+1)
                ):
                    raise ArithmeticError((d, m, k))
    print(f"Passed {len(cases)} special cases and 14 crossing families.")


if __name__ == "__main__":
    self_test()
