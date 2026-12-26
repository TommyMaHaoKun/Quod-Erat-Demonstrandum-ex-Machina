"""Cross-check the data inside the bounded Lean proof by a separate numerical route."""
import csv
import math
import re
from pathlib import Path
from hashlib import sha256
try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int


def require(condition, note):
    if not condition:
        raise ValueError(note)


def declarations(lean):
    blocks = {}
    def read_terms(expr):
        terms = iter(expr.replace("(", " ").replace(")", " ").split())
        def read_tree():
            token = next(terms)
            if token == "join":
                return read_tree() + read_tree()
            if token == "leaf":
                return [int(next(terms))]
            return blocks[token]
        factors = read_tree()
        require(next(terms, None) is None, expr)
        return factors

    for line in lean.splitlines():
        definition = re.fullmatch(r"def (b\d+_\d+) := (.+)", line)
        if definition:
            blocks[definition[1]] = read_terms(definition[2])
        step = re.fullmatch(r"\s*certify (\d+) (.+) (\d+) \(by decide \+kernel\) \(by decide \+kernel\) \(by decide \+kernel\)", line)
        if step:
            yield int(step[1]), read_terms(step[2]), int(step[3])


def lucas(n, factors, a):
    exponent = math.prod(factors)
    Q = Integer(exponent + 1)
    require(1 < a < Q and pow(Integer(a), exponent, Q) == 1, ("complete exponent", n))
    # Interleaved groups of factors. Aggregate all gcd tests into one check.
    todo = [(factors, Integer(a))]
    residue = Integer(1)
    while todo:
        group, base = todo.pop()
        if len(group) == 1:
            residue = residue * (base - 1) % Q
        else:
            odd, even = group[1::2], group[::2]
            todo.append((odd, pow(base, math.prod(even), Q)))
            todo.append((even, pow(base, math.prod(odd), Q)))
    require(math.gcd(int(residue), int(Q)) == 1, ("complementary exponents", n))
    return exponent


def main():
    root = Path(__file__).resolve().parent.parent
    source = root/"lean/oeis-a343087.R1.H2.R1.H1.lean"
    public = root/"equality/witnesses.tsv"
    for path in [source, public]:
        print(path.name, sha256(path.read_bytes()).hexdigest())
    rows = list(declarations(source.read_text(encoding="utf-8-sig")))
    require([n for n, _, _ in rows] == list(range(4, 513)), "certificate indices")
    with public.open(encoding="utf-8-sig") as file:
        entries = list(csv.DictReader(file, delimiter="\t"))
    extra = [(int(item["n"]), int(item["last_prime"]), int(item["base"])) for item in entries]
    require(extra == [(n, factors[-1], a) for n, factors, a in rows if n > 304], "published rows")
    size = max(10000, max(max(factors) for _, factors, _ in rows))
    marked = bytearray(size + 1)
    primes = []
    powers = []
    for p in range(2, size + 1):
        if marked[p]:
            continue
        primes.append(p)
        v = p
        while v <= size:
            powers.append(v)
            v *= v
        for m in range(p * p, size+1, p):
            marked[m] = 1
    powers.sort()
    require(len(powers) >= 1024, "truncated cost list")
    gaps = []
    for n, factors, a in rows:
        require(len(set(factors)) == len(factors) == n, ("squarefree", n))
        require(all(p in primes for p in factors), ("primes", n))
        require(factors[:-1] == primes[:n-1], ("prefix", n))
        predecessor = lucas(n, factors, a)
        lower = math.factorial(2*n+1)
        D = math.prod(powers[:2*n])
        require(predecessor < lower <= D, ("thresholds", n))
        gaps.append((lower // predecessor, n))
        if n % 64 == 0:
            print("Validated through", n, flush=True)
    margin, i = min(gaps)
    print("Certificates", len(rows), "complementary powers", sum(len(t) for _, t, _ in rows))
    print("Minimum integer quotient", margin, "at", i)
    print("All rows agree with the declared finite hypothesis.")


if __name__ == "__main__":
    main()
