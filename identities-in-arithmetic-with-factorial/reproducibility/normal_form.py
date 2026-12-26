"""Compare two arithmetic terms by the normal form in Theorem 1.

Use natural numerals, variable names, +, *, parentheses and fact(...).
The representation is a sorted tuple of (monomial, coefficient) pairs.
A monomial is a sorted tuple of (atom, exponent) pairs. An atom is
either ("x", name) or ("!", polynomial). All stored numbers are positive.
"""
import ast
from collections import Counter
from math import factorial


def constant(n):
    if n < 0:
        raise ValueError("natural number expected")
    return (((), n),) if n else ()


def atom(kind, key):
    return (((((kind, key), 1),), 1),)


def add(p, q):
    result = Counter(dict(p))
    result.update(dict(q))
    return tuple(sorted(result.items()))


def mul(p, q):
    result = Counter()
    for left, a in p:
        for right, b in q:
            powers = Counter(dict(left))
            powers.update(dict(right))
            result[tuple(sorted(powers.items()))] += a * b
    return tuple(sorted(result.items()))


def fact(p):
    c = 0
    if p and not p[0][0]:
        c = p[0][1]
        p = p[1:]
    if not p:
        return constant(factorial(c))
    result = atom("!", p)
    for j in range(1, c + 1):
        result = mul(result, add(p, constant(j)))
    return result


def normalize(text):
    def visit(node):
        if isinstance(node, ast.Name):
            return atom("x", node.id)
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return constant(node.value)
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Add):
                return add(visit(node.left), visit(node.right))
            if isinstance(node.op, ast.Mult):
                return mul(visit(node.left), visit(node.right))
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "fact" and len(node.args) == 1 and not node.keywords):
            return fact(visit(node.args[0]))
        raise ValueError("use variables, natural numerals, +, *, and fact(...)")

    return visit(ast.parse(text, mode="eval").body)


def equivalent(left, right):
    return normalize(left) == normalize(right)


def postfix(tokens):
    """Normalize the stack encoding of OMA.S_mo_486328, or reject it."""
    stack = []
    for i in tokens:
        if type(i) is not int or i < 0:
            return None
        if i < 2:
            stack.append(constant(i))
        elif i in (2, 3):
            if len(stack) < 2:
                return None
            b, a = stack.pop(), stack.pop()
            stack.append((add if i == 2 else mul)(a, b))
        elif i == 4:
            if not stack:
                return None
            stack.append(fact(stack.pop()))
        else:
            stack.append(atom("x", i - 5))
    return stack[0] if len(stack) == 1 else None


def same_function(left, right):
    a, b = postfix(left), postfix(right)
    return a is not None and a == b


def specialize(*polynomials):
    """The injective substitution of Section 1 on a finite input family."""
    names = set()
    base = 2

    def scan(p):
        nonlocal base
        for monomial, _ in p:
            for (kind, key), e in monomial:
                if kind == "x":
                    names.add(key)
                    base = max(base, e + 1)
                else:
                    scan(key)

    for p in polynomials:
        scan(p)
    weights = {name: base**i for i, name in enumerate(sorted(names))}

    def substitute(p):
        result = []
        for monomial, c in p:
            exponent = 0
            factors = []
            for (kind, key), e in monomial:
                if kind == "x":
                    exponent += weights[key] * e
                else:
                    factors.append((("!", substitute(key)), e))
            if exponent:
                factors.append((("x", "x"), exponent))
            result.append((tuple(sorted(factors)), c))
        return tuple(sorted(result))

    return weights, tuple(map(substitute, polynomials))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    args = parser.parse_args()
    print("equal" if equivalent(args.left, args.right) else "different")
