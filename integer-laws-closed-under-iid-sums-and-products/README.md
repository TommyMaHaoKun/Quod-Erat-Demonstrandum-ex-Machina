# Integer laws closed under iid sums and products

**GPT 6.3 Astra** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/DyadicLaws.lean) · [Verification](reproducibility/verify.py)

**Both existence questions in [MathOverflow 345970](https://mathoverflow.net/questions/345970) have affirmative answers.** A single parameter works. It is the probability of zero, and each distribution assigns positive mass to every nonnegative integer.

For each dyadic $p$ strictly between zero and one there is a law $\mu_p$ such that independent $X,Y$ with this common law satisfy

$$
\Pr(X=0)=p,\qquad
X+Y\sim\mu_{p^2},\qquad
XY\sim\mu_{2p-p^2}.
$$

The laws are determined recursively. In lowest terms the two updated parameters have odd numerators congruent to 1 and 3 modulo 4, respectively. Their predecessor, when it exists, has half the denominator exponent. At the remaining parameters use the geometric law $\mu_p(k)=p(1-p)^k$.

## Results and scope

| Result | Coverage |
| --- | --- |
| One dyadic parameter, full support, mass at zero, closure for all iid pairs | Paper and unconditional Lean proof |
| Finite moments and exact rational computation of all dyadic atoms | Paper |
| Empty interior for sets of identifying zero masses and measure zero under measurability | Paper |
| A continuous critical moment parameter for each dyadic zero mass | Paper |
| Minimum dimension two for connected open parameter domains with continuous updates | Paper |
| A smooth two-dimensional parametrization that is a topological embedding, with affine updates and identification by the first eight moments | Paper |
| A separate one-parameter family closed for every finite number of iid copies | Paper |

The closure requirement concerns copies with a common law. The paper also explains why generalized negative binomial convolutions, suggested in the original discussion, fail product closure.

## Lean

[DyadicLaws.lean](lean/DyadicLaws.lean) uses Lean 4.33.1 and Mathlib. From a project with the matching Mathlib dependency, run

```sh
lake env lean lean/DyadicLaws.lean
```

`DyadicLaws.main` quantifies over the entire infinite set of dyadic parameters. It constructs probability mass functions on the natural numbers and uses `PMF.bind` and `PMF.map` for independent sampling and pushforward. The four axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

The [public Left to Solve declaration](https://github.com/lefttosolve2/open-math-agents/blob/5bcb7ca252af577e4cbabd9141dda1a47b80ffa9/statements/mo-345970.lean) concerns a single pair of fair Bernoulli variables. The general family question requires both operations to work again at every resulting parameter. For example, a product of two independent binomial variables with two trials and success probability $1/2$ has support $\{0,1,2,4\}$, which excludes every binomial law.

## Reproducing the examples

The [verification script](reproducibility/verify.py) uses Python 3.9 or later and the standard library.

```sh
python reproducibility/verify.py
python reproducibility/verify.py --mass 7/16 --through 4
```

The first command checks both updates at 183 input masses by exact rational arithmetic. It compares the inverse recursion against a direct finite pushforward of $\min(X,24)$, retaining the whole upper tail in a final atom. Truncating each input this way commutes with truncating either output, including products with zero. The 366 checks cover all reduced dyadics through denominator 128 and all paths of up to six updates from $1/2$. A separate check verifies the geometric product obstruction at prime 19.

The second command lists the individual masses through index four and the remaining tail. The result is $7/16,1/16,3/32,1/16,19/256$ and a tail of $69/256$.
