"""Integral cellular chains of the six-sheeted cover in Hillman's Lemma 1.

Chains are rows of coefficients in the left regular modules. Translation
on the left labels the sheets. Boundary matrices act on the right.
"""

from itertools import permutations


G = list(permutations(range(3)))
e, a, b = (0, 1, 2), (1, 0, 2), (1, 2, 0)


def mul(g, h):
    return tuple(g[i] for i in h)


def word(s):
    x = e
    for letter in s:
        x = mul(x, {"a": a, "b": b, "B": mul(b, b)}[letter])
    return x


def translate(cells):
    """Expand a group-ring row into all six left translates."""
    return [
        [sum(sign for sign, term in cell if mul(g, word(term)) == h)
         for cell in cells for h in G]
        for g in G
    ]


def fox(relator):
    """Fox derivatives in the two generators, evaluated in S3."""
    row = [[], []]
    for i, symbol in enumerate(relator):
        j = 0 if symbol == "a" else 1
        if symbol == "B":
            row[j].append((-1, relator[:i+1]))
        else:
            row[j].append((1, relator[:i]))
    return translate(row)


def zero_product(x, y):
    assert len(x[0]) == len(y)
    return all(sum(u*v for u, v in zip(row, col)) == 0
               for row in x for col in zip(*y))


def primitive_rank(x):
    """Certify integral equivalence to an identity block and zeros."""
    m = [row[:] for row in x]
    k = 0
    while m and m[0] and any(any(row) for row in m):
        pivot = next(((i, j) for i, row in enumerate(m)
                      for j, entry in enumerate(row) if abs(entry) == 1), None)
        if pivot is None:
            raise ArithmeticError("A nonzero block without a unit pivot remains")
        i, j = pivot
        u = m.pop(i)
        for row in m:
            q = row[j]*u[j]
            for h in range(len(row)):
                row[h] -= q*u[h]
            assert row[j] == 0
            row.pop(j)
        # Column operations now clear all other entries in the pivot row.
        k += 1
    return k


def main():
    if not __debug__:
        raise SystemExit("Use ordinary Python with assertions enabled.")
    assert len(G) == 6 and word("aa") == e and word("abaBB") == e
    assert {word(s) for s in ("", "b", "bb", "a", "ba", "bba")} == set(G)
    d1 = translate([[(1, "a"), (-1, "")]]) + translate([[(1, "b"), (-1, "")]])
    d2 = fox("aa") + fox("abaBB")
    d3 = translate([[(1, "a"), (-1, "")],
                    [(-1, "ba"), (1, "a"), (1, "bb"), (-1, "b")]])
    assert zero_product(d2, d1) and zero_product(d3, d2)
    assert zero_product([[1]*6], d3)
    ranks = [primitive_rank(m) for m in (d1, d2, d3)]
    assert ranks == [5, 7, 5]
    cells = [6, 12, 12, 6]
    betti = [n - i - j for n, i, j in zip(cells, [0]+ranks, ranks+[0])]
    assert betti == [1, 0, 0, 1]
    print("Boundary ranks:", ranks, "with every nonzero invariant factor equal to 1.")
    print("Integral homology ranks:", betti, "with no torsion.")
    print("The sum of the six top cells is a primitive invariant generator.")


if __name__ == "__main__":
    main()
