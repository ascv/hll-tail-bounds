"""Exact register moments and the tail bounds of the paper (paper/paper.tex).

Model: n distinct items, m registers, an ideal hash. Each item picks a
register uniformly and gets a rank R with P(R = k) = 2^-k, k >= 1.
M_j is the largest rank in register j (0 if empty), X_j = 2^-M_j,
Z = sum_j X_j, and the raw estimator is E = alpha * m^2 / Z.

Notation used everywhere: lam = n/m, Y = lam * X,
mu = E[Y], sigma2 = Var(Y), beta2 = sigma2 / mu^2.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import mpmath as mp

mp.mp.dps = 50
TINY = 5e-324    # smallest positive float
MIN_NORMAL = 2.2250738585072014e-308

Real = Any  # an mpmath number

ALPHA_INF = 1 / (2 * math.log(2))


def standard_alpha(m: int) -> float:
    """The constants every implementation uses (Flajolet et al. 2007)."""
    if m == 16:
        return 0.673
    if m == 32:
        return 0.697
    if m == 64:
        return 0.709
    return 0.7213 / (1 + 1.079 / m)


def cdf(k: int, n: int, m: int) -> Real:
    """P(M <= k) = (1 - 2^-k / m)^n, exact, for k >= 0."""
    return mp.exp(n * mp.log1p(-mp.mpf(2) ** -k / m))


def _scales(n: int, m: int) -> int:
    """Number of register values to sum over: the law of M is centred
    near log2(n/m), so the range grows with the load."""
    return 400 + max(0, int(mp.ceil(mp.log(mp.mpf(n) / m, 2)))) if n > m else 400


def _positive(x) -> float:
    """float(x), but never 0.0 for a positive bound that underflows: the
    events bounded here have positive probability, so zero would not be
    an upper bound. Below the normal range, where a float has few digits
    or none, the value is rounded up."""
    v = float(x)
    return math.nextafter(v, 1.0) if v < MIN_NORMAL else v


def raw_moment(j: int, n: int, m: int, terms: int | None = None) -> Real:
    """E[X^j] = (1 - 2^-j) * sum_{k>=0} 2^-jk * P(M <= k)   (Lemma 2)."""
    total = mp.mpf(0)
    for k in range(_scales(n, m) if terms is None else terms):
        total += mp.mpf(2) ** (-j * k) * cdf(k, n, m)
    return (1 - mp.mpf(2) ** -j) * total


def pmf(n: int, m: int, kmax: int | None = None) -> list[Real]:
    """P(M = k) for k = 0..kmax."""
    kmax = _scales(n, m) if kmax is None else kmax
    c = [cdf(k, n, m) for k in range(kmax + 1)]
    return [c[0]] + [c[k] - c[k - 1] for k in range(1, kmax + 1)]


@dataclass
class Register:
    """Everything the theorems need about one register, computed exactly."""

    n: int
    m: int
    lam: Real
    mu: Real        # E[Y]
    ey2: Real       # E[Y^2]
    sigma2: Real    # Var(Y)
    beta2: Real     # sigma2 / mu^2
    c: Real         # scale of the right tail of Y (Lemma 4)
    kappa: Real     # c / mu

    def centre(self, alpha: float | None = None) -> Real:
        """n-tilde = alpha * m^2 / E[Z] = alpha * n / mu."""
        a = standard_alpha(self.m) if alpha is None else alpha
        return a * self.n / self.mu


def register(n: int, m: int) -> Register:
    lam = mp.mpf(n) / m
    ex = raw_moment(1, n, m)
    ex2 = raw_moment(2, n, m)
    mu = lam * ex
    ey2 = lam**2 * ex2
    # Var from the pmf, to avoid cancellation when lam is small.
    p = pmf(n, m)
    sigma2 = lam**2 * mp.fsum(pk * (mp.mpf(2) ** -k - ex) ** 2 for k, pk in enumerate(p))
    c = max(mp.mpf(1), 2 * mp.exp(-mu) / sigma2 + mp.mpf(1) / 11)
    return Register(n, m, lam, mu, ey2, sigma2, sigma2 / mu**2, c, c / mu)


# ---------------------------------------------------------------- Theorem 2

def upper_tail_bound(eps: float, m: int, beta2, _kappa=None) -> float:
    """Bound on P(E >= (1 + eps) * n-tilde), eps > 0."""
    e = mp.mpf(eps)
    return _positive(mp.exp(-m * e**2 / (2 * (1 + e) * ((1 + e) * beta2 + e / 3))))


def lower_tail_bound(eps: float, m: int, beta2, kappa) -> float:
    """Bound on P(E <= (1 - eps) * n-tilde), 0 < eps < 1."""
    e = mp.mpf(eps)
    return _positive(mp.exp(-m * e**2 / (2 * (1 - e) * ((1 - e) * beta2 + kappa * e))))


# --------------------------------------------------------------- Corollary 2

def simple_bound(eps: float, m: int) -> float:
    """Two-sided bound on P(|E - n| >= eps * n) for m = 2^p >= 64, n >= 5m,
    the standard alpha_m, and b <= eps < 1 where b = 1.08/m + 3e-4."""
    b = 1.08 / m + 3e-4
    if eps <= b:
        return 1.0
    return _positive(min(mp.mpf(1), 2 * mp.exp(-m * (eps - b) ** 2 / (2.2 * (1 + 1.2 * eps) ** 2))))


def registers_needed(eps: float, delta: float) -> int:
    """Smallest power of two m >= 64 for which simple_bound(eps, m) <= delta."""
    m = 64
    while simple_bound(eps, m) > delta:
        m *= 2
    return m


# ------------------------------------------------------------- Theorem 3

def kl(q, p):
    """Kullback-Leibler divergence between Bernoulli(q) and Bernoulli(p)."""
    q, p = mp.mpf(q), mp.mpf(p)
    out = mp.mpf(0)
    if q > 0:
        out += q * mp.log(q / p)
    if q < 1:
        out += (1 - q) * mp.log((1 - q) / (1 - p))
    return out


def linear_counting_bounds(eps: float, n: int, m: int) -> tuple[float, float]:
    """(bound on P(L >= (1+eps) n), bound on P(L <= (1-eps) n)) for
    L = m * ln(m / V), V the number of empty registers.

    A positive bound too small for a float comes back as the smallest
    positive float, not as zero."""
    if m == 1:      # V = 0 and L is infinite as soon as n >= 1
        return (1.0, 0.0) if n >= 1 else (0.0, 1.0)
    lam = mp.mpf(n) / m
    p0 = (1 - mp.mpf(1) / m) ** n
    q_hi = mp.exp(-(1 + eps) * lam)   # L >= (1+eps) n  <=>  V/m <= q_hi
    q_lo = mp.exp(-(1 - eps) * lam)   # L <= (1-eps) n  <=>  V/m >= q_lo
    up = _positive(mp.exp(-m * kl(q_hi, p0))) if q_hi < p0 else 1.0
    lo = _positive(mp.exp(-m * kl(q_lo, p0))) if q_lo > p0 else 1.0
    return up, lo
