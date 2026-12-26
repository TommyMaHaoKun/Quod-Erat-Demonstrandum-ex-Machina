# Small discrepancy for binary linear forms

**GPT 6.3 Astra** · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proofs](lean/) · [Arithmetic checks](reproducibility/)

For an infinite set $A$ of positive integers let $P_A(x)$ count ordered pairs $(a,b)\in A^2$ with $2a+3b\le x$. The paper constructs such a set and a constant $c>0$ for which

$$
P_A(x)=\frac{\pi x}{\sqrt 6}+O\left(x^{1/4}\exp\left(-c(\log x)^{4/5}\right)\right).
$$

With $C=\pi/\sqrt 6$ and $r_{2,3}(m)$ counting the pairs of weight exactly $m$, this gives

$$
\sum_{m=0}^N\left(r_{2,3}(m)-C\right)
=P_A(N)-C(N+1)
=o\left(\frac{N^{1/4}}{\sqrt{\log N}}\right).
$$

This is a counterexample to the [classical-rate statement at Left to Solve](https://lefttosolve.com/p/mo-156813). The question originates in [MathOverflow 156813](https://mathoverflow.net/questions/156813) and [Sárközy and Sós, Problem 7.2](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=17). The optimal error for these coefficients remains open.

## Power saving

The [addendum](power/power-saving.pdf) improves the error for every pair of distinct positive integers $p,q$ and every prescribed slope $C>0$ to

$$
P_{p,q;A}(x)=Cx+O_{p,q,C}(x^{499/2000}).
$$

It uses the notation and numbered equations of the main paper. The [source and checks](power/) include an exact test of 74 exponent inequalities and a Lean proof of the sensitivity estimate used in selecting points.

## Classification for two coefficients

For fixed positive integers $p,q$ put $P_{p,q;A}(x)=\#\{(a,b)\in A^2:pa+qb\le x\}$. Corollary 4 gives the following classification at the classical Erdős–Fuchs rate.

**Unequal coefficients.** If $p\ne q$, then for every $C>0$ one can find an infinite set $A$ of positive integers and a constant $c>0$ with

$$
P_{p,q;A}(x)=Cx+O_{p,q,C}\left(x^{1/4}\exp\left(-c(\log x)^{4/5}\right)\right).
$$

**Equal coefficients.** If $p=q$, evaluating at $x=pN$ and applying the [classical Erdős–Fuchs theorem](https://doi.org/10.1112/jlms/s1-31.1.67) excludes $P_{p,p;A}(x)=Cx+o(x^{1/4}/\sqrt{\log x})$ for every $C>0$.

## Proof

The continuous density $x^{-1/2}$ has the exact linear pair count. The proof replaces it by probability densities concentrated on short intervals, each of mass one.

* Alternating binary digits keep the main nonzero frequencies in each component from occurring in ratio $2:3$. Randomly chosen rates separate different components.
* A correction at smaller scales makes the terms from the two axes small in mean square. Correlating a second correction with changes in the short intervals cancels the remaining terms in expectation. Variance estimates make the cancellation uniform in the threshold.
* Independent selection of one point per interval, followed by rounding to distinct positive integers, preserves the stated bound.

Sections 3–6 construct the densities. Sections 7–9 prove the analytic estimates. Section 10 proves positivity and completes the integer construction. Section 11 reduces the coefficients to a coprime pair, uses alternate digits in base $q$ to separate the frequencies, and rescales the real points before rounding to prescribe the slope.

## Verification

Run both scripts from this directory with Python 3.9 or newer. They use only the standard library.

```sh
python reproducibility/verify.py
python reproducibility/verify_bases.py
```

The first script checks 29 exponent comparisons in exact rational arithmetic, the Fourier cancellations for dyadic slot counts through $Q=256$, Walsh identities through seven bits, and the finite pair-count formula for every subset of $\{1,\ldots,7\}$.

The second covers all 43 choices of $2\le q\le16$ and $k\ge1$ with $q^k\le256$. It checks the slot counts, geometric sums, and divisibility for 4,746,844 possible frequency coincidences. It also verifies the effects of interchanging coefficients, removing a common factor and taking equal coefficients on all subsets of $\{1,\ldots,5\}$ for $1\le p,q\le16$. The asymptotic existence argument is in the paper.

## Lean scope

[DigitSeparation.lean](lean/DigitSeparation.lean) is independent of the problem statement. For a base $q\ge2$ and a coefficient $p$ coprime to $q$, `DigitSeparation.reflected_no_resonance` proves that nonzero Fourier sums of the reflected slots at positive indices $m,n$ imply $qm\ne pn$. The proof works for composite bases. It includes the vanishing sum at nonzero multiples of the period, with the individual slot integrals represented by differences of powers. The result for negative indices follows in the paper by conjugation.

[FinitePrefixes.lean](lean/FinitePrefixes.lean) uses the exact [upstream declaration](https://github.com/lefttosolve2/open-math-agents/blob/5bcb7ca252af577e4cbabd9141dda1a47b80ffa9/statements/mo-156813.lean).

* `SmallDiscrepancy.disproof_iff_prefixes` gives a necessary and sufficient condition for the negation of the declaration. A single positive $C$ and error envelope $b=o(N^{1/4}/\sqrt{\log N})$ must work for finite witnesses of every length. Compactness makes the witnesses consistent and the linear main term forces infinitude.
* `SmallDiscrepancy.disproof_of_log_squared_prefixes` proves that a common eventual bound $K N^{1/4}/(\log N)^2$ on those finite discrepancies suffices. The construction of the witnesses is the hypothesis left to the paper.

The three main Lean theorems use only `propext`, `Classical.choice` and `Quot.sound`. The analytic construction has not been formalized.

To check the files, use a fresh [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache and Lean 4.33.1. From the checkout root, set `PREFIX_FILE` to the absolute path of `lean/FinitePrefixes.lean` and `DIGIT_FILE` to the absolute path of `lean/DigitSeparation.lean`. Then run

```sh
lake env lean "$DIGIT_FILE"
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/5bcb7ca252af577e4cbabd9141dda1a47b80ffa9/statements/mo-156813.lean -o OMAStatements/S_mo_156813.lean
lake env lean -o .lake/build/lib/lean/OMAStatements/S_mo_156813.olean OMAStatements/S_mo_156813.lean
lake env lean "$PREFIX_FILE"
```

The upstream statement contains a placeholder. The reduction uses its type and the definition of $r_{2,3}$.
