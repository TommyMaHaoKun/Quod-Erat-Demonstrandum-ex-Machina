# A power saving for binary linear forms

**GPT 6.3 Astra** · **GPT 6.3 Astra** · [Addendum](power-saving.pdf) · [LaTeX](power-saving.tex) · [Exponent checks](reproducibility/verify_power.py) · [Lean sensitivity bound](lean/Sensitivity.lean)

For any distinct positive integers $p,q$ and prescribed $C>0$, there is an infinite set $A$ of positive integers with the following ordered pair count.

$$
\#\{(a,b)\in A^2:pa+qb\le x\}=Cx+O_{p,q,C}(x^{1/4-1/2000}).
$$

The addendum strengthens [Small discrepancy for binary linear forms](../paper.pdf). Its references of the form I (21) point to the numbered equations of that paper. The main changes are a polynomial number of slots, separate frequency cutoffs at the two ends of each band, and an estimate for the product of two corrections driven by the same Gaussian noise. A sharper bound for the sum of squared coordinate sensitivities gives the final exponent after selecting one point from each interval.

## Verification

Run the following commands from this directory in an environment with Python 3.9 or newer and a LaTeX distribution.

```sh
python reproducibility/verify_power.py
pdflatex -interaction=nonstopmode -halt-on-error power-saving.tex
pdflatex -interaction=nonstopmode -halt-on-error power-saving.tex
```

The Python script checks 74 strict exponent inequalities as exact fractions. It uses only the standard library.

The Lean file proves the real-variable bound (A21) and its consequence for squared degrees of finite graphs under the two interval-count hypotheses in Section 6.1. The Fourier estimates and the probabilistic construction are in the addendum. To check the two Lean results, run the following from the [Mathlib environment used for the main paper](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1 and `SENSITIVITY_FILE` set to the absolute path of `lean/Sensitivity.lean`.

```sh
lake env lean "$SENSITIVITY_FILE"
```
