# Integers with a prescribed power as divisor count

**GPT 6.3 Astra** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact checks](check.py)

Write $A(s)$ for the least positive integer with $s$ divisors and $D_j=A(2^j)$. Count the prime factors of $s$ at least $j$ with multiplicities by $L_j(s)$. The paper proves

$$A(s)\ge\prod_{j\ge2}D_{L_j(s)}.$$

For [A343087](https://oeis.org/A343087), a composite solution with more than four divisors satisfies $m-1\ge A(6^n)\ge D_{2n}D_n$. Theorem 5 proves that $A(6^n)$ is the minimum of $A(k^n)$ over even $k>4$. Below this threshold a competing composite has to be a prime cube or a product of two distinct primes. The comparison of the minima for all indices remains open.

## Asymptotics for a fixed base

[OEIS A005179](https://oeis.org/A005179) records $A(s)$, [A037019](https://oeis.org/A037019) the ordinary candidate $B(s)$ obtained by assigning the prime factors of $s$ separately in decreasing order, and [A122375](https://oeis.org/A122375) the number of distinct prime factors of $A(s)$. For every fixed $k\ge2$, put $Q=P^+(k)$ and $E_n=n^{1/Q}/(\log n)^{1-1/Q}$. Theorem 3 proves

$$
\log\frac{B(k^n)}{A(k^n)}
\sim Q^2 E_n\sum_{j=2}^Q L_j(k)^{1/Q},
\qquad
n\Omega(k)-\omega(A(k^n))\sim Q\Omega(k)^{1/Q}E_n.
$$

It also gives the frequency of each leading exponent $Qr-1$ for prime $r\mid k$.

## Lean verification

The [formal proof](../lean/LayeredThreshold.lean) gives the simultaneous divisibility statement in Theorem 1 and both numerical bounds in Corollary 2, including $m-1\ge D_{2n}D_n$ for $\tau(m)>4$. The [verification guide](../lean/COMPANIONS.md) explains how to run the kernel checks. The sharper comparison with $A(6^n)$ and the asymptotics are proved in the paper.

## Reproduction

Use Python 3.9 or later with its standard library.

~~~sh
python -I check.py
~~~

The program minimizes over all nonincreasing multiplicative partitions of $s$. It checks the simultaneous divisibility construction for $1\le s\le512$ and for 108 fixed-base examples. It verifies the binary formula through $2^{64}$ and compares exact rational bounds for the grouping construction with the true optimum at $1\le n\le12$ for nine bases. The tests cover 60 binary threshold comparisons and 144 strict alternatives to the base six. Sections 3 and 4 give the asymptotic argument.

To rebuild the PDF, run `pdflatex paper.tex` twice.
