# The minimum support for a gap in complete mixability

**GPT 6.3 Astra** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/FiveValues.lean) · [Integer checks](reproducibility/verify.py)

This answers [Denewade, Section 2.7, question (a), page 11](https://intelligentactuaries.com/research/mixability/mixability.pdf#page=12). A finite multiset has a **gap** at order $n$ if its empirical law admits a constant-sum coupling of $n$ copies while the multiset admits no arrangement of $n$ permutations with constant column sums.

| Order | Minimum number of distinct values |
| --- | ---: |
| $n=2$ | No gap |
| $n=3$ | 7 |
| $n=4$ | 6 |
| $n\ge5$ | 5 |

Denewade reports five-value examples for $5\le n\le9$ and a reviewer enumeration excluding five-value examples for $n=3,4$. The finite argument below includes the six-value case at order three. The explicit family covers every order from seven onward.

## Column types

Write the increasing support as $v_1<\cdots<v_k$, with positive counts $p_i$ summing to $m$. The forced sum is $c=n(v\cdot p)/m$. A type is a nonnegative integer vector $u$ with $\sum u_i=n$ and $v\cdot u=c$.

A coupling exists exactly when $np$ is a nonnegative real combination of types. Indeed, expected counts under a coupling are $np/m$. Conversely, divide combination coefficients by $m$ and uniformly permute the coordinates of the chosen type. An arrangement exists exactly when the coefficients can be chosen as integers. For sufficiency, assign the $np_i$ copies to $p_i$ original positions, $n$ copies per position. The bipartite multigraph joining positions to columns is $n$-regular, hence decomposes by Hall's theorem into $n$ perfect matchings. Each matching yields one permutation.

For $n=2$ the common law must be symmetric about $c/2$, so ordering the rows oppositely works. For $k\le4$ the convex hull of the types has dimension at most two when $k\ge2$. Its lattice points are all types. Triangulate it into lattice simplices, further subdividing at every other lattice point. Every resulting triangle is unimodular in the induced affine lattice by Pick's theorem, and every resulting segment is primitive. Thus any lattice point of the $m$-fold dilation is a sum of $m$ types, by integral barycentric coefficients after scaling. The one-point cases are immediate. These facts already appear in Denewade's paper.

## The small-order lower bounds

It remains to exclude $(k,n)=(5,3),(6,3),(5,4)$. The following finite argument covers arbitrary ordered real supports and arbitrary counts.

Suppose a real combination exists. By eliminating linear dependencies, write $p=\sum_{i=1}^r\lambda_i u_i$ with independent types and all $\lambda_i>0$. Put the types in the rows of $A$. Since $v-(c/n)\mathbf1$ is nonzero and in the right kernel of $A$, we have $r\le k-1$. Let $D_j(A)$ be the gcd of the absolute values of its $j$-rowed minors, with $D_0=1$. Choose such a representation first minimizing $r$ and then minimizing the positive integer $D_r(A)$.

A type corresponds to a sorted tuple of $n$ support indices. The selected tuples form an antichain under coordinatewise comparison, since strict dominance would increase the sum. Together they cover every index. Enumerate all antichains of at most $k-1$ tuples covering every index, discarding dependent rows. The exact counts are as follows. The three tests are applied in order.

| $(k,n)$ | Independent | Divisibility | Excluded kernel | Replacement |
| --- | ---: | ---: | ---: | ---: |
| $(5,3)$ | 140 | 139 | 0 | 1 |
| $(6,3)$ | 1035 | 1017 | 8 | 10 |
| $(5,4)$ | 5028 | 4895 | 108 | 25 |

1. If $D_r\mid nD_{r-1}$, each $n\lambda_i$ is integral. For any nonzero maximal minor $d$, Cramer's rule gives $d\lambda_i$ as a determinant with the corresponding row replaced by the restriction of $p$. This is a multiple of $D_{r-1}$. Bézout's identity gives the same divisibility for $D_r\lambda_i$. This yields the required arrangement.
2. When $r=k-1$, the signed maximal minors give a generator of the right kernel. If its coordinates are neither strictly increasing nor strictly decreasing, the stipulated support is impossible.
3. In every remaining case there is a nonnegative integer row $t$ of sum $n$ expressible as $t=\sum_i\beta_i u_i$ with $0<\max_i\beta_i<1$. The entry sums imply $\sum\beta_i=1$, so $t$ is another type. Take $\theta=\min_{\beta_i>0}\lambda_i/\beta_i$, attained at $j$. Replace $u_j$ by $t$, taking coefficient $\theta$ on $t$ and coefficients $\lambda_i-\theta\beta_i$ on the other rows. Every maximal minor is multiplied by $\beta_j$, so the rows stay independent and their gcd strictly decreases. A vanishing coefficient would contradict minimality of $r$ after discarding the corresponding row. Otherwise the gcd decrease contradicts the second minimum.

The [integer verification](reproducibility/verify.py) enumerates every antichain in lexicographic order, computes all minors by cofactor expansion, and searches all sorted tuples for the replacement, checking the full vector identity by integer arithmetic. Run it with Python 3.9 or later.

## Examples for orders three through six

Each row of the table lists support, counts, and centre. For the types ordered by increasing lexicographic order of their sorted entries, the coefficient vector in the last column gives profile $hp$. This supplies the coupling. Every type uses the indicated special value a multiple of $g$ times, while $np$ violates this divisibility. All types and equalities are checked in the same script. The examples at orders three through five are from Denewade's Theorems 2.16 and 2.19.

| $n$ | Support | Counts | $c$ | $(v,g)$ | $h$ | Coefficients |
| ---: | --- | --- | ---: | --- | ---: | --- |
| 3 | 0,1,2,3,4,6,10 | 1,1,1,1,1,2,1 | 12 | (1,2) | 6 | 3,3,3,3,3,1 |
| 4 | 0,2,3,6,7,18 | 1,1,1,1,1,1 | 24 | (2,3) | 12 | 4,4,4,4,2 |
| 5 | 0,2,3,5,9 | 1,1,2,2,4 | 27 | (0,2) | 2 | 1,1,1,1 |
| 6 | 0,16,20,21,25 | 1,4,2,1,1 | 100 | (25,4) | 4 | 1,1,1,3 |

## Five values at every order $n\ge7$

Put $r=\lfloor(n-1)/2\rfloor$, $A=2r+1$, $B=2r-1$, $D=AB$. Then $r\ge3$, $n=2r+1$ or $2r+2$, and $r\nmid n$. Use support and counts

$$
v=(0,rB,rA,D-4r,D),\qquad p=(2n-3r-1,3,2r-2,r-1,1).
$$

The support is increasing since $D-4r-rA=2r^2-5r-1>0$. The counts sum to $2n$. Each of the following rows gives the four nonzero-value counts in a type, padded with zeros to length $n$.

$$
U=(A,0,0,0),\quad V=(0,B,0,0),\quad W=(1,1,r,0),\quad T=(0,0,0,r).
$$

Their weighted sums are all $rD$, and $U+(r-1)V+(r-1)W+T$ has profile $rp$, including the padding. This proves existence of the coupling and fixes the centre at $rD$.

For any type write $(x,y,z,j)$ for its four nonzero-value counts. Reducing its sum modulo $r$ gives $z+j\equiv0\pmod r$. Since $D>8r$, the two largest support values exceed $D/2$, so $z+j<2r$. If $j>0$, we have $z+j=r$ and the sum equation reduces to

$$
Bx+Ay=4z<4r.
$$

Since $3B>4r$ and $A+B=4r$, the only possible positive left sides below $4r$ are $B,A,2B$. None is divisible by four. Thus $z=0$ and $j=r$. The largest value must occur a multiple of $r$ times. An arrangement would use it $n$ times, which is impossible.

## Files

- [Exact enumeration](reproducibility/verify.py) covers the three small-order lower bounds and the four individual examples.
- [Lean arithmetic](lean/FiveValues.lean) verifies strict ordering, padding, the witness identities and the obstruction for every order at least seven. Run with Lean 4.33.1. The small-support enumeration is in Python.
