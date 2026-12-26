# Comparing the two minima through index 512

**GPT 6.3 Astra** · [Proof, Section 7](../paper.pdf) · [Certificates](witnesses.tsv) · [Verifier](verify.py)

The [earlier table](../../least-primes-with-power-of-two-divisor-count-a343087/) gives both minima through index 304. This extension certifies that the two minima agree at every index from 305 through 512. The new rows need only furnish upper bounds on the least primes.

Each line of the table lists $n,q,g$. The candidate prime is
$$p=1+q\prod_{i=1}^{n-1}p_i,$$
where $p_i$ is the $i$th prime. Trial division checks the factors, and a binary tree of modular powers verifies that $g$ has order $p-1$ modulo every prime divisor of $p$. This proves primality. The program also checks
$$p-1<(2n+1)!\le D_{2n}.$$
The composite exclusion in Section 7 now gives equality of the two minima.

Run from this folder with Python 3.9 or later. The optional python-flint package accelerates the modular powers. Use the --python option for pure Python.

~~~sh
python verify.py
~~~

The run checks 208 rows and 84,968 cofactor congruences. At $n=512$ the last factor is 4889 and the Lucas base is 3. The canonical certificate stream consists of the data rows, with tabs and a single LF per row. Its SHA-256 digest is

~~~text
68e3ef9d00bcd377e50517a2614c136592f4426bbbd164b0abd8fc199588d629
~~~

## A Lean proof for the entire interval

The [bounded-witness file](../lean/oeis-a343087.R1.H2.R1.H1.lean) proves two theorems. The first, `A343Equality.bounded`, supplies 509 prime witnesses with the factorial bound at indices 4 through 512. The second, `A343Equality.minima_512`, proves that one integer attains both minima at every index from 1 through 512. It combines the witnesses with the composite lower bound, the well-ordering of the naturals, and the elementary cases proved in [the parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a343087.R1.lean). See the [Lean reproduction guide](../lean/COMPANIONS.md).

An [independent Python check](check_lean.py) reads the factor trees from the Lean source, splits their factors into interleaved groups and combines the modular tests into one gcd per candidate. It also computes the least possible product of $2n$ distinct costs and checks all 208 rows against the published table.

~~~sh
python check_lean.py
~~~

There are 131,322 complementary exponents across the 509 witnesses. The smallest value of $\lfloor(2n+1)!/(p-1)\rfloor$ is 1,728 at $n=4$.
