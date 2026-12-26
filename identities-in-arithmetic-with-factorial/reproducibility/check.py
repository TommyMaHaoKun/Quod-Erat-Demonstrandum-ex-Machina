"""Regression tests and a bounded independent evaluation of the normalizer."""
import ast
from itertools import product
from math import factorial, prod
from random import Random

from normal_form import equivalent, normalize, same_function, specialize


def direct(text, env):
    def value(node):
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Call):
            n = value(node.args[0])
            if n > 30:
                raise OverflowError("test budget")
            return factorial(n)
        u, v = value(node.left), value(node.right)
        return u + v if isinstance(node.op, ast.Add) else u * v
    return value(ast.parse(text, mode="eval").body)


def evaluate(p, env):
    def factor(symbol):
        tag, arg = symbol
        if tag == "x":
            return env[arg]
        return factorial(evaluate(arg, env))
    return sum(c * prod(factor(a)**k for a, k in monomial)
               for monomial, c in p)


def main():
    # The six postfix predicates exercise malformed inputs and distinct variables.
    assert same_function([0, 4], [1])
    assert same_function([5, 1, 2, 4], [5, 1, 2, 5, 4, 3])
    assert not same_function([5, 4], [6, 4])
    assert not same_function([], [])
    assert not same_function([0, 1], [1])
    assert not same_function([2], [2])
    yes = [
        ("0", "x*0"),
        ("fact(0)", "1"),
        ("fact(5)", "120"),
        ("fact(x+2)", "(x+1)*(x+2)*fact(x)"),
        ("fact(x*(y+1))", "fact(x*y+x)"),
        ("fact(fact(x)+1)", "(fact(x)+1)*fact(fact(x))"),
        ("fact(fact((x+1)*y)+2)",
         "(fact(x*y+y)+1)*(fact(y*x+y)+2)*fact(fact(y+x*y))"),
        ("fact(fact(x+1)+x*y+1)",
         "(fact(x+1)+x*y+1)*fact((x+1)*fact(x)+y*x)"),
    ]
    no = [
        ("fact(x)", "1"),
        ("x*x", "x"),
        ("fact(x*x+y)", "fact(x+y*y)"),
        ("fact(fact(x)+x)", "fact(fact(x))*fact(x)"),
        ("fact(x)*fact(2*x)", "fact(3*x)"),
        ("4" + "*fact(x)*fact(3*x)*fact(4*x)" * 4,
         "3" + "*fact(2*x)" * 10 + "*fact(6*x)" * 2),
    ]
    for left, right in yes + no:
        expected = (left, right) in yes
        assert equivalent(left, right) == expected
        _, (p, q) = specialize(normalize(left), normalize(right))
        assert (p == q) == expected
    for text in ("-1", "x/y", "True", "foo(x)", "fact()", "x**2"):
        try:
            normalize(text)
        except ValueError:
            continue
        raise AssertionError(text)

    rand = Random(486328)

    def term(d):
        if not d or rand.randrange(5) == 0:
            return rand.choice(("0", "1", "2", "x", "y"))
        if rand.randrange(3) == 0:
            return "fact(" + term(d - 1) + ")"
        return "(" + term(d - 1) + rand.choice(("+", "*")) + term(d - 1) + ")"

    grid = [dict(x=x, y=y) for x, y in product(range(3), repeat=2)]
    count = 0
    polynomials = []
    while count < 1000:
        text = term(4)
        try:
            direct(text, grid[-1])
        except OverflowError:
            continue
        p = normalize(text)
        for point in grid:
            assert direct(text, point) == evaluate(p, point), (text, point)
        polynomials.append(p)
        count += 1
    weights, outputs = specialize(*polynomials)
    assert len(set(polynomials)) == len(set(outputs))
    print("Identities:", len(yes), "Nonidentities:", len(no))
    print("Random terms:", count, "Grid comparisons:", count * len(grid))
    print("Distinct forms before and after specialization:", len(set(outputs)))
    print("Weights:", weights)


if __name__ == "__main__":
    main()
