# Tail bounds for the HyperLogLog estimator

The paper *Explicit tail bounds for HyperLogLog* ([paper/paper.pdf](paper/paper.pdf),
source in `paper/paper.tex`) and the scripts that produce every number,
check and figure in it. One optional experiment uses the
[HLL](https://github.com/ascv/HyperLogLog) Python extension, a C
implementation of the sketch.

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
Corollary 3). Underestimation for every $n$ and $m$ (Theorem 5) is a
bound that `hllertl.under_bound_best` evaluates numerically.

## Limits

* The hash values are assumed uniform and independent. The comparison
  with the C library is evidence, not proof, that a hash function used
  in practice behaves the same.
* The proofs were developed and checked with AI tools, as the paper
  describes in its section "Use of AI tools". No proof assistant (such as
  Lean or Isabelle) has been used to check the proofs.
* One bound (Lemma 10 of the paper) relies on a computation in exact
  integer interval arithmetic, in `verify_ertl.py`.

## Files

| file | purpose |
|---|---|
| `paper/paper.tex`, `paper/paper.pdf` | the paper (build with `latexmk -pdf paper.tex` in `paper/`) |
| `hlltail.py` | raw estimator: exact register moments and the bounds as functions |
| `verify_lemmas.py` | raw estimator: evaluates both sides of the inequalities of the proofs, at 50 digits |
| `simulate.py` | raw estimator: Monte Carlo of the exact model against the bounds |
| `hllertl.py` | Ertl's estimator: constants and bounds as functions |
| `verify_ertl.py` | Ertl's estimator: numerical checks, and the interval enclosure of Lemma 10 |
| `simulate_ertl.py` | Ertl's estimator: Monte Carlo against the bounds, optionally with the C library |
| `make_figures.py`, `make_figures_ertl.py` | draw the figures into `figures/` (PDF and PNG) |
| `results/` | output of the last run of the scripts |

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
conversion to a float is rounded up. A bound too small to
represent is returned as the smallest positive float, never as zero. Zero
is returned only for an event that cannot happen.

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

## License

The code is under the MIT license (see `LICENSE`). The paper is under
CC BY 4.0.
