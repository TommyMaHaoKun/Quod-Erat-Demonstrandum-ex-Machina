# A parity reduction for monotone count vectors

**GPT 6.3 Astra**

The original question is Conjecture 2.27 of A. Denewade, *Complete and Joint Mixability* (2026), p. 21. It asks for a partition into blocks of equal size and equal sum. This note proves an exact test for lifting any specified partition of the halved values. It also disproves two possible shortcuts for choosing that partition. The original conjecture remains open here.

## The original conjecture

Let $n,m,K,c$ be integers with $n\ge2$, $m,K\ge1$, $c\ge K$. Let $y_0\ge\cdots\ge y_K\ge0$ be integers with $\sum_v y_v=nm$ and $\sum_v v y_v=cm$. The conjecture asks whether the multiset with $y_v$ copies of $v$ always splits into $m$ rows of length $n$ and sum $c$.

## Parity bounds

Extend $y$ by zero and write each value as $2i+\varepsilon$ with $\varepsilon\in\{0,1\}$. For $0\le i\le\lfloor K/2\rfloor$ define
$$ q_i=y_{2i}+y_{2i+1},\qquad z_i=y_{2i+1},\qquad \delta_i=y_{2i}-y_{2i+1},\qquad O=\sum_i z_i. $$
The quotient counts $q_i$ are nonincreasing. In fact,
$$ q_i-q_{i+1}-\delta_i-\delta_{i+1}=2(y_{2i+1}-y_{2i+2})\ge0. $$
The odd count satisfies $2O\le nm$, and if $c$ is odd then $O\ge m$.

To prove both bounds, decompose the input into $y_h-y_{h+1}$ copies of each layer $0,\ldots,h$. Such a layer has $u=\lfloor(h+1)/2\rfloor$ odd elements and sum $u(2\lfloor h/2\rfloor+1)$. We have $2u\le h+1$. For odd $c$, the factor $2\lfloor h/2\rfloor+1$ is at most $c$ since $h\le c$. Summation gives $cm\le cO$.

## Exact lifting criterion

Fix any partition of the quotient multiset into $m$ rows of length $n$. Let $R_{ji}$ count value $i$ in row $j$. Set $s_j=\sum_i iR_{ji}$ and $d_j=c-2s_j$. There is a lift with the original histogram and row sums $c$ if and only if each $d_j\ge0$ and every set $J$ of rows satisfies
$$ \sum_{j\in J}d_j\ \le\ \sum_i\min\left(z_i,\sum_{j\in J}R_{ji}\right). \tag{1} $$

Indeed, $d_j$ counts the slots in row $j$ that must be made odd. The available odd entries of quotient $i$ give at most the indicated minimum to $J$. Conversely, send flow from a source to quotient vertices with capacities $z_i$, from quotient $i$ to row $j$ with capacities $R_{ji}$, and from row $j$ to the sink with capacity $d_j$. The total demand equals $mc-2\sum_i i q_i=O$.

For a cut with exactly the rows $J$ on the sink side, minimizing over placements of the quotient vertices gives capacity
$$ \sum_{j\notin J}d_j+\sum_i\min\left(z_i,\sum_{j\in J}R_{ji}\right). $$
By (1) this is at least $O$. The integral max-flow theorem gives an integer flow saturating all supplies and demands. In each cell $(j,i)$, replace as many quotient slots by $2i+1$ as the flow through that cell, and every remaining slot by $2i$. This is the required lift.

## Balancing the quotient sums

Call a partition balanced if the quotient row sums differ by at most one. In every valid lift this is equivalent to the odd counts per row differing by at most two, because $d_j=c-2s_j$.

For $n=2$ or $3$, every valid lift is balanced. Indeed the $d_j$ are between $0$ and $n$ and have the parity of $c$. For every $n\ge4$ there are solvable inputs with no balanced lift, even though their quotient counts are monotone.

### An even target

For any $n\ge4$ take $c=4$, $m=7$ and
$$ y=(7n-16,10,2,2,2). $$
This is nonincreasing. A solution is given by the following rows with zeros added to reach length $n$.
$$ (4),\ (4),\ (1,3),\ (1,3),\ (2,2),\ (1,1,1,1),\ (1,1,1,1). $$
In every solution the two fours occupy two distinct rows containing only even values. Balance would force at most two odd entries in each other row. This gives at most ten odd entries, whereas the histogram has twelve.

### An odd target

For any $n\ge6$ take $c=5$, $m=6$ and
$$ y=(6n-20,16,1,1,1,1). $$
Again the counts are nonincreasing. A solution consists of $(5)$, $(1,4)$, $(2,3)$ and three copies of $(1,1,1,1,1)$, with zeros added as before. The row containing five has only one odd entry. Balance allows at most three odd entries in each other row, hence at most sixteen altogether. The histogram has eighteen.

Both constructions also work after multiplying every multiplicity and the row count by the same positive integer. The witnesses repeat, and the counting contradictions scale by that factor.

## Why the choice of quotient rows matters even at order three

Take $n=m=3$, $c=6$ and $y=(2,2,2,1,1,1)$. Then $q=(4,3,2)$ and $z=(2,1,1)$. Consider the balanced quotient rows
$$ (0,0,2),\quad (0,0,2),\quad (1,1,1). $$
The first two rows together require four odd entries. Their combined capacity in (1) is only three. On the same input, the balanced quotient rows
$$ (0,0,2),\quad (0,1,2),\quad (0,1,1) $$
lift to $(0,1,5)$, $(0,2,4)$ and $(1,2,3)$.

Thus the remaining problem is to choose a quotient partition satisfying (1) with nonnegative demands. Monotonicity and balanced quotient sums alone do not settle these simultaneous inequalities.
