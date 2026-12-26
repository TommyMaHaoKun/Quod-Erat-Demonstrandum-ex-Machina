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
