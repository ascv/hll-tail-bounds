# Explicit tail bounds for HyperLogLog

Joshua Andersen, 31 December 2026

**Paper:** [paper/paper.pdf](paper/paper.pdf) (LaTeX source in
[paper/paper.tex](paper/paper.tex))

This repository contains the paper and the Python scripts used for it.
The scripts compute the numbers quoted in the paper, run its numerical
checks and draw its figures. All numbers and figures in the paper come
from these scripts. There is also a formalization of the theorems in
Isabelle/HOL (see [Formal verification](#formal-verification)). One
optional experiment uses the
[HLL](https://github.com/ascv/HyperLogLog) Python extension, a C
implementation of the sketch.

## Abstract

HyperLogLog estimates the number $n$ of distinct items in a stream using
$m$ small registers. Its familiar relative standard error is about
$1.04/\sqrt m$, but a standard error alone says little about the
probability of a large estimation error. We prove explicit,
non-asymptotic bounds on the probability that the estimate differs from
$n$ by more than a given fraction, for two estimators under an ideal
hash model.

For the raw estimator of Flajolet et al. we obtain Bernstein-type bounds
from the negative association of the registers. At large loads $n/m$ the
quadratic term of the exponent has approximately the rate suggested by
the classical variance calculation. With the usual normalising
constants, $m = 2^p \ge 64$ and $n \ge 5m$, the bound is a closed
formula: for example, $m = 8192$ registers guarantee a relative error
below 5% with probability at least 99%. At small loads the raw estimate
concentrates about a value far from $n$.

Ertl's improved estimator corrects this using the number of empty
registers, and our bounds for it are centred at a point $n^\ast$ within
a relative $10^{-5}$ of $n$ at every load. We bound overestimation by an
explicit formula for all $n$ and $m$. The general bound for
underestimation is evaluated numerically, and for $n \ge 8m$ there is a
closed two-sided form about $n$, by which $6354$ registers suffice in
the example above. For overestimation we replace the corrected
denominator by a sum over the registers. In a model with independent
registers and a Poisson number of items, we subtract the component of
this sum that is explained by linear regression on the number of items,
and then condition on that number. The resulting variance constant is
also the variance of the normal limit at a fixed load. After centring
and scaling at the current load, Ertl's estimator is asymptotically
standard normal as $m \to \infty$ exactly when $n^2/m \to \infty$.

## Results

All results assume an ideal hash function, with $n$ distinct items and
$m$ registers.

**Raw estimator.** For $E = \alpha_m m^2 / \sum_j 2^{-M_j}$ with
$m = 2^p \ge 64$, $n \ge 5m$ and $b \le \varepsilon < 1$, where
$b = 1.08/m + 3\cdot10^{-4}$ (Corollary 2):

$$\mathbb{P}\bigl(|E - n| \ge \varepsilon n\bigr) \le
2\exp\Bigl(-\frac{m\,(\varepsilon - b)^2}{2.2\,(1 + 1.2\,\varepsilon)^2}\Bigr).$$

The general statement (Theorem 2) holds for all $n$, $m$ and
$\varepsilon$. There is also a bound for linear counting (Theorem 3).

**Ertl's improved estimator.** For
$\hat E = \alpha_\infty m^2 / (Z + m\varphi(C_0/m))$ with $n \ge 8m$ and
$b = 2.5\cdot10^{-4} \le \varepsilon < 1$ (Corollary 5):

$$\mathbb{P}\bigl(|\hat E - n| \ge \varepsilon n\bigr) \le 5\exp\Bigl(-\frac{m\,(\varepsilon - b)^2}{2.2\,(1 + 1.45\,\varepsilon)^2}\Bigr).$$

Overestimation is bounded explicitly for every $n$ and $m$ (Theorem 4,
Corollary 3). The bound for underestimation at every $n$ and $m$
(Theorem 5) has to be evaluated numerically, which
`hllertl.under_bound_best` does.

## Formal verification

The directory [`formal/`](formal/) contains a formalization of the
paper's results in the proof assistant Isabelle/HOL. Isabelle checks
every proof in it. There are no unfinished proofs (`sorry`) and no added
axioms.

The formalization covers Theorems 1 to 5, Corollaries 1 to 5 and
Proposition 1, under the hypotheses stated in the paper, together with
the lemmas they rest on. The table below notes where a lemma is stated
less generally than in the paper. The formalization does not cover:

* The two propositions on asymptotic normality (the section "Ertl's
  estimator: limit theorems"). They use a theorem of Janson that the
  paper cites, and no tail bound depends on them.
* The Fourier formula in Lemma 5. The four numerical bounds of that
  lemma are proved, by another route, and the other results use only
  those.
* Most of the remarks.
* The scripts and the numbers they print.

The table lists the formal statements of each result. The names are
those used in the theory files. Most statements are made in the locale
`hll`, which fixes $n \ge 1$ items and $m \ge 1$ registers.

| paper | formal statements | theory |
|---|---|---|
| Theorem 1 | `sum_upper_tail`, `sum_lower_tail` | `HLL_Raw` |
| Theorem 2 | `raw_estimator_upper_tail`, `raw_estimator_lower_tail` | `HLL_Raw` |
| Corollary 1 | `constants_64`, `centre_ratio_64`; second part: `constants_at_large_load`, `raw_constants_at_large_loads` | `HLL_Main` |
| Corollary 2 | `raw_estimator_about_n`, `original_estimator_about_n` | `HLL_Main` |
| Theorem 3 | `linear_counting_underestimation`, `linear_counting_overestimation`, `linear_counting_remarks` | `HLL_Main` |
| Theorem 4 | `ertl_overestimation_window`, `ertl_overestimation_halfline`, `ertl_overestimation` | `HLL_Main` |
| Corollary 3 | `ertl_overestimation_point`, `ertl_overestimation_sqrt`, `ertl_overestimation_5` | `HLL_Main` |
| Theorem 5 | `ertl_underestimation_chernoff`, `ertl_underestimation_chernoff_le_bernstein`, `ertl_underestimation_bernstein` | `HLL_Main` |
| Corollary 4 | `ertl_underestimation_8` | `HLL_Main` |
| Corollary 5 | `ertl_estimator_about_n` | `HLL_Main` |
| Proposition 1 | `finite_width`, `finite_width_thresholds` | `HLL_Main` |
| Remark "Finite hash width" | `finite_hash_width` | `HLL_Main` |
| Propositions 2 and 3 | not formalized | |
| Lemma 1 | `reg_neg_assoc` | `HLL_Model` |
| Lemma 2 | `prob_reg_le`; `moment_series` | `HLL_Model`; `HLL_Corollaries` |
| Lemma 3 | `Y_exp_dominated`; the two moment bounds: `Y_moment_bounds` | `HLL_Model`; `HLL_Raw` |
| Lemma 4 | `mgf_left_bennett`, `mgf_right` (the proofs use `mgf_left`, a weaker form of the left bound derived from it) | `HLL_Analytic` |
| Lemma 5 | `dyadic_sum_bounds_holds` (the numerical bounds only) | `HLL_Lemma5` |
| Lemma 6 | `moments_16` | `HLL_Main` |
| Lemma 7 | (i), (ii), for events determined by the total number of items and the registers: `transfer_window_up`, `transfer_window_down`; (iii): `window_probabilities`, `window_probabilities_left` | `HLL_Poisson`; `HLL_Main` |
| Lemma 8 | (a): `preg_cdf`, `preg_power`, `preg_exp_dominated`; (b): `correction_at_x0`; (c): `register_covariance`, `register_covariance_cases` | `HLL_Poisson`, `HLL_Poisson_Register`; `HLL_Main` |
| Lemma 9 | `adj_moments`, `adj_mu_kappa`, `adj_var_beta`, `adj_Y_nonneg`, `adj_mu_pos` (stated for the summand minus its lower bound) | `HLL_Ertl_Adjusted` |
| Lemma 10 | `uniform_constants` | `HLL_Main` |
| Lemma 11 | (a): `empty_registers_entropy`; (b): `empty_registers_upper`, `empty_registers_lower`, `empty_registers_lower_halfline` | `HLL_Main` |

The caveats are under [Limits](#limits) and the command to check the
formalization is under [Running](#running).

## Limits

* The hash values are assumed uniform and independent. The comparison
  with the C library suggests that a hash function used in practice
  behaves the same, but it does not prove it.
* The proofs were developed and checked with AI tools, as the paper
  describes in its section "Use of AI tools". The tail bounds have since
  been checked in Isabelle/HOL; the two limit propositions have not.
* Isabelle checks the proofs. Whether the formal definitions and
  statements say what the paper says can only be judged by reading
  them. The files to read are
  [`formal/HLL_Model.thy`](formal/HLL_Model.thy), which defines the
  model, the end of [`formal/HLL_Raw.thy`](formal/HLL_Raw.thy)
  (Theorems 1 and 2), and [`formal/HLL_Main.thy`](formal/HLL_Main.thy),
  which collects the other statements.
* The formalization was written with Claude Fable 5.2 under the
  direction of the author and reviewed with OpenAI Codex, as the paper's
  proofs were. The author and these tools compared the formal statements
  with the paper. No other person has reviewed the formalization. It was
  made after the paper was written, and the paper does not mention it.
* The formal results with numerical constants (Lemmas 5, 6 and 10 and
  Corollaries 1 to 5) depend on Isabelle's code generator as well as on
  its kernel: their numerical steps are interval computations run by the
  `approximation` method. Theorems 1 to 5, Lemmas 8 and 11 and
  Proposition 1 depend on the kernel alone.
* One bound (Lemma 10 of the paper) relies on a computation in exact
  integer interval arithmetic, in `verify_ertl.py`. The formalization
  proves the same bound with Isabelle's interval arithmetic and does not
  use the script.

## Files

| file | purpose |
|---|---|
| [`paper/paper.tex`](paper/paper.tex), [`paper/paper.pdf`](paper/paper.pdf) | the paper (build with `latexmk -pdf paper.tex` in `paper/`) |
| [`hlltail.py`](hlltail.py) | raw estimator: exact register moments and the bounds as functions |
| [`verify_lemmas.py`](verify_lemmas.py) | raw estimator: evaluates both sides of the inequalities of the proofs, at 50 digits |
| [`simulate.py`](simulate.py) | raw estimator: Monte Carlo of the exact model against the bounds |
| [`hllertl.py`](hllertl.py) | Ertl's estimator: constants and bounds as functions |
| [`verify_ertl.py`](verify_ertl.py) | Ertl's estimator: numerical checks, and the interval enclosure of Lemma 10 |
| [`simulate_ertl.py`](simulate_ertl.py) | Ertl's estimator: Monte Carlo against the bounds, optionally with the C library |
| [`make_figures.py`](make_figures.py), [`make_figures_ertl.py`](make_figures_ertl.py) | draw the figures into [`figures/`](figures/) (PDF and PNG) |
| [`results/`](results/) | output of the last run of the scripts |
| [`formal/`](formal/) | the Isabelle/HOL formalization (see "Formal verification") |

## Figures

`python3 make_figures.py` and `python3 make_figures_ertl.py` redraw all of
them; add `--resimulate` to redo
the ten million simulated sketches behind Figure 1 (about 40 seconds on 16
cores; the counts are cached in `results/tail_counts_*.csv`).

| figure | shows |
|---|---|
| `fig1_tail_probabilities` | simulated tail frequencies against Theorem 2, Gerin's bound, Chebyshev and the normal approximation, for $m = 128$ and $m = 1024$ |
| `fig2_rate_functions` | exponent per register of each bound against the Gaussian rate $\varepsilon^2/(2\beta^2)$ |
| `fig3_constants_vs_load` | the centre $\tilde n/n$ and the constants $\beta^2$, $\kappa$ as functions of $n/m$ |
| `fig4_registers_needed` | registers needed for a given error and failure probability |
| `fig5_negative_association` | exact $\mathrm{Var}(Z)/(m\,\mathrm{Var}(X_1))$: how far the registers are from independent |
| `fig6_ertl_variance_constant` | $\beta_f^2$ and $\beta_E^2$ against the load, with the simulated variance of Ertl's estimator |
| `fig7_ertl_tail_probabilities` | simulated tails of Ertl's estimator against Theorems 4, 5 and Corollary 5 |

## Running

Needs Python 3 with `numpy` and `mpmath`.

```bash
python3 verify_lemmas.py     # about 2 minutes
python3 simulate.py          # about 2 minutes
# also compare with the real C extension (built HLL module in that directory):
python3 simulate.py --hll-path /path/to/HyperLogLog
```

For Ertl's estimator (these also need `scipy`):

```bash
python3 verify_ertl.py       # about 35 seconds
python3 simulate_ertl.py --hll-path /path/to/HyperLogLog   # about 4 minutes
```

All four exit with status 1 if any inequality fails.

To check the formalization you need Isabelle2026 and the Archive of
Formal Proofs for that release (the copy of 30 December 2026 was used);
the formalization builds on its entry *Negative_Association*.

```bash
isabelle build -d /path/to/afp/thys -D formal    # about 3 minutes
```

The first run also builds the sessions that the formalization depends
on, which takes longer.

## Using the bound

```python
from hlltail import register, upper_tail_bound, lower_tail_bound, simple_bound, registers_needed

simple_bound(0.05, 4096)        # P(|E - n| >= 5% of n) <= 0.035
registers_needed(0.05, 0.01)    # 8192 registers for 5% error with probability 99%

r = register(n=100_000, m=1024)     # exact constants for one (n, m)
upper_tail_bound(0.1, 1024, r.beta2)             # P(E >= 1.1 * r.centre())
lower_tail_bound(0.1, 1024, r.beta2, r.kappa)    # P(E <= 0.9 * r.centre())
```

The functions evaluate the bounds in floating point and do not round
outwards, so treat the last digits as approximate. Only the final
conversion to a float is rounded up. A bound too small to represent is
returned as the smallest positive float. Zero is returned only for an
event that cannot happen.

The numerical bounds of `hllertl` (Theorem 5 and the bounds on empty
registers) are meant for sketch sizes that occur in practice. The
exponent of Theorem 5 is a difference of terms of order `m`, each known
to about 16 digits, so its rounding error grows with `m`. The code adds a
margin of 2^-48 times the size of the numbers that enter the exponent.
The margin is not a proved error bound. It grows in proportion to `m`,
and it makes the bound trivial (equal to 1) where the exponent is not
much larger than `m` times 2^-48: for `m` = 2^50 that is a deviation of a
few standard errors. For `n >= 8m` the search also takes the closed form
of Corollary 4, which involves no such margin. The bound of Lemma 11(a)
on empty registers is computed with 100 digits. Loads `n/m` must fit in
a float (below about 1e308). The theorems themselves have no such
limits.

## Citing

```bibtex
@misc{andersen2026explicit,
  author       = {Andersen, Joshua},
  title        = {Explicit tail bounds for {HyperLogLog}},
  year         = {2026},
  month        = dec,
  note         = {Manuscript},
  howpublished = {\url{https://github.com/ascv/hll-tail-bounds}}
}
```

The same data is in [`CITATION.cff`](CITATION.cff), which GitHub shows
under "Cite this repository".

## License

The code is under the MIT license (see [`LICENSE`](LICENSE)). The paper
is under CC BY 4.0.
