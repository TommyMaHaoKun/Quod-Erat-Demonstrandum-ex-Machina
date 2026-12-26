"""Exact checks for a 4 by 4 matrix with local square roots.

Uses Python 3.9 or newer and the standard library.
Run python verify.py or python verify.py 35 625 to print roots modulo chosen integers.
"""
from itertools import permutations
from math import prod
from sys import argv

M = (
    (-510, -2312, 0, 0),
    (68, -510, 0, 0),
    (0, 0, -442, -476),
    (0, 0, 340, -578),
)
T = (
    (0, -34, 0, 0),
    (1, 0, 0, 0),
    (0, 0, 1, -7),
    (0, 0, 5, -1),
)
# B5 / 5 and B7 / 7 are two rational roots.
B5 = (
    (0, 0, -12750, -9010),
    (0, 0, 1700, -2890),
    (1, 1, 0, 0),
    (0, 5, 0, 0),
)
B7 = (
    (0, 0, 2822, -3570),
    (0, 0, 442, 476),
    (0, -49, 0, 0),
    (7, -7, 0, 0),
)


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def make(f):
    return tuple(tuple(f(i,j) for j in range(4)) for i in range(4))


def mul(X, Y):
    return make(lambda i,j: sum(X[i][k]*Y[k][j] for k in range(4)))


def det(X):
    def term(p):
        inversions = sum(i<j and p[i]>p[j] for i in range(4) for j in range(4))
        return (-1)**inversions * prod(X[i][p[i]] for i in range(4))
    return sum(map(term, permutations(range(4))))


def root_mod(n):
    """CRT on the 5-part and the factor coprime to 5."""
    if n < 1:
        raise ValueError("the modulus must be positive")
    t = n
    while t % 5 == 0:
        t //= 5
    s = n // t
    a = s * pow(5*s, -1, t)
    b = t * pow(7*t, -1, s)
    return make(lambda i,j: (a*B5[i][j]+b*B7[i][j]) % n)


def check_mod(n):
    X = root_mod(n)
    Y = mul(X, X)
    check(all((Y[i][j]-M[i][j]) % n == 0 for i in range(4) for j in range(4)), n)
    return X


def quadratic_identity():
    # Products of sparse polynomials in u, v, j, t with monomials
    # represented by sorted strings of letters.
    def times(*factors):
        out = {"": 1}
        for f in factors:
            new = {}
            for a,b in out.items():
                for c,d in f.items():
                    m = "".join(sorted(a+c))
                    new[m] = new.get(m, 0)+b*d
            out = new
        return out

    def combine(*summands):
        out = {}
        for n,f in summands:
            for a,b in f.items():
                out[a] = out.get(a, 0)+n*b
        return {k:v for k,v in out.items() if v}

    U = {"ju": 1, "tu": 5, "jv": -7, "tv": -1}
    V = {"ju": 1, "tv": 1}
    m = {"uu": 5, "uv": -2, "vv": 7}
    h = {"jj": 7, "jt": 2, "tt": 5}
    check(combine((1,times(U,U)),(34,times(V,V))) == times(m,h), "norm identity")
    c = {"u": 5, "v": -1}
    check(combine((1,times(c,c)), (34, {"vv":1})) == combine((5,m)), "first norm")


def prime_checks():
    sq17 = {k*k%17 for k in range(1,17)}
    check(2 in sq17 and 19%17 in sq17 and 5 not in sq17, "squares mod 17")
    check({k*k%5 for k in range(5)}.isdisjoint({17*(2+r)**2%5 for r in [-1,1]}),
          "nonsquares mod 5")
    for r in range(5):
        for s in range(5):
            U = -510-r*r+34*s*s
            V = 68-2*r*s
            check((U*U+34*V*V)%5, "norm nonzero mod 5")
    # After removing powers of 17 from x²+34y² its unit is
    # a nonzero square or twice a nonzero square modulo 17.
    leading = sq17 | {2*u%17 for u in sq17}
    check(leading==sq17, "leading units")
    check(not (sq17 & {u*pow(5,-1,17)%17 for u in leading}), "unit of m")
    print("Nonzero square residues modulo 17:", sorted(sq17))


def verify():
    check(M == make(lambda i,j: 68*T[i][j]-510*(i==j)), "linear relation")
    check(mul(T,T) == make(lambda i,j: -34*(i==j)), "T square")
    check(det(M)==(2*17*19)**4, "determinant")
    print("det(M) =", det(M), "= 646^4")
    for d,B in [(5,B5),(7,B7)]:
        check(mul(B,B) == make(lambda i,j: d*d*M[i][j]), d)
        print("B"+str(d)+"^2 =", d*d, "M")
    quadratic_identity()
    prime_checks()
    print("Polynomial identities and all residue checks passed.")
    for n in range(1,1001):
        check_mod(n)
    for n in [5**15, 7**15, 5**9*7**11*2**50*17**4*19**5]:
        check_mod(n)
    print("CRT tests passed for moduli 1 through 1000 and three prime-power products.")


if __name__ == "__main__":
    verify()
    for arg in argv[1:]:
        n = int(arg)
        print("One square root modulo", n)
        for row in check_mod(n):
            print(*row)
