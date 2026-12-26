# A parity obstruction to complete mixability on consecutive integers

**GPT 6.3 Astra** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](lean/ConsecutiveSupport.lean) · [Integer checks](reproducibility/verify.py)

This answers Ali Denewade's [open question (b) in Section 2.7, p. 11](https://intelligentactuaries.com/research/mixability/mixability.pdf#page=12) in the affirmative. A distribution on twelve consecutive integers admits a constant-sum coupling of three copies, while its 18-element multiset admits no corresponding arrangement of three permutations. The example has nonmonotone counts. The monotonicity hypothesis in Conjecture 2.27 excludes it.

## Proof

Take the multiplicities of the values 0 through 11 to be

$$
p=(1,4,1,1,1,3,1,1,1,1,1,2).
$$

The 18 entries have sum 90. The common sum of three coupled copies must therefore be 15. We show that the profile $kp$ can be partitioned into triples of sum 15 exactly when the nonnegative integer $k$ is even.

For $k=2$ use the following triples.

| Triple | Copies |
| --- | ---: |
| $(0,4,11)$ | 1 |
| $(0,5,10)$ | 1 |
| $(1,3,11)$ | 2 |
| $(1,4,10)$ | 1 |
| $(1,5,9)$ | 2 |
| $(1,6,8)$ | 2 |
| $(1,7,7)$ | 1 |
| $(2,2,11)$ | 1 |
| $(5,5,5)$ | 1 |

Their profile is $2p$. Repeating this list gives every even multiple.

For necessity, give the twelve values the scores

$$
f=(-1,-2,0,2,1,0,1,1,1,2,1,0).
$$

For $0 \le a \le b \le d \le 11$ with $a+b+d=15$, the middle entry runs from $\max(a,4-a)$ to $\lfloor(15-a)/2\rfloor$. The corresponding sums $f_a+f_b+f_d$ in increasing order of $b$ are

| $a$ | Allowed $b$ | Scores |
| ---: | --- | --- |
| 0 | 4 to 7 | 0, 0, 2, 1 |
| 1 | 3 to 7 | 0, 0, 0, 0, 0 |
| 2 | 2 to 6 | 0, 3, 3, 1, 2 |
| 3 | 3 to 6 | 6, 4, 3, 4 |
| 4 | 4 to 5 | 3, 2 |
| 5 | 5 | 0 |

Every score is nonnegative. Since $p\cdot f=0$, each triple in a partition must have score zero. The only such triple containing 2 is $(2,2,11)$. The total count of 2 is $k$, so $k$ must be even.

Choose uniformly from the 12 displayed triples, counting repetitions, and then permute the three coordinates uniformly. Each coordinate has law $2p/36=p/18$, and the sum is always 15. Three permutations of the 18 entries with all column sums equal would partition $3p$ into triples of sum 15. The odd case just proved rules this out.

## Verification

- [Lean certificate](lean/ConsecutiveSupport.lean) proves the classification for every multiplier using the Lean 4.33.1 core library. Run `lean lean/ConsecutiveSupport.lean`.
- [Integer verification](reproducibility/verify.py) checks the witness and the 21 possible unordered triples. Run `python reproducibility/verify.py`.
