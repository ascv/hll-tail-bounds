"""Constants and tail bounds for Ertl's improved estimator (paper/paper.tex).

Estimator (ideal hash, unbounded ranks):

    D = Z + m * phi(C0 / m),     E_hat = ALPHA_INF * m^2 / D,

where Z = sum_j 2^-M_j, C0 is the number of empty registers and
phi(x) = sigma(x) - x = sum_{k>=1} 2^(k-1) x^(2^k).

Everything here is computed in the Poisson model P_lam: registers are
independent, register j receives N_j ~ Poisson(lam) items and M_j is the
largest of N_j geometric ranks, so P(M_j <= k) = exp(-lam 2^-k). The model
with exactly n items is P_lam conditioned on sum_j N_j = n (lam = n/m).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable

import mpmath as mp
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import gammaln, logsumexp

mp.mp.dps = 40
Real = Any

ALPHA_INF = 1 / (2 * math.log(2))
TINY = 5e-324        # smallest positive float
ROUNDING = 2.0 ** -48     # allowance for rounding, relative to each term: about 16 ulps
ATOMS_MAX_LOAD = 1e5     # above it `linear` does not list the atoms of (N, M)


def _exp_up(logv) -> float:
    """exp(logv) as a float for a bound that is positive and at most 1,
    moved up to the next float: the conversion rounds to nearest, which
    can fall below the value, and a positive bound must not become zero.
    This covers the last step only; the exponent itself is not rounded
    outwards."""
    v = float(mp.exp(logv))
    return math.nextafter(v, math.inf) if v < 1 else v


def window_width(n: int) -> int:
    """ceil(2 sqrt n) - 1, the window width of Lemma 7, in integers:
    it equals floor(sqrt(4n - 1)), and n may be too large for a float."""
    return math.isqrt(4 * n - 1) if n >= 1 else 0


def _expm1_minus(x: float) -> float:
    """e^x - 1 - x without cancellation near zero."""
    if abs(x) >= 0.5:
        return math.expm1(x) - x
    total, term, j = 0.0, x * x / 2, 2
    while abs(term) > 1e-18 * abs(total):
        total += term
        j += 1
        term *= x / j
    return total


# ------------------------------------------------------------------ phi

def phi(x) -> Real:
    """phi(x) = sum_{k>=1} 2^(k-1) x^(2^k), 0 <= x < 1."""
    x = mp.mpf(x)
    if x == 0:
        return mp.mpf(0)
    total, k = mp.mpf(0), 1
    while True:
        term = mp.mpf(2) ** (k - 1) * x ** (2**k)
        total += term
        if term < mp.mpf(10) ** -45 * (1 + total):
            return total
        k += 1


def dphi(x) -> Real:
    """phi'(x) = sum_{k>=1} 2^(2k-1) x^(2^k - 1)."""
    x = mp.mpf(x)
    if x == 0:
        return mp.mpf(0)
    total, k = mp.mpf(0), 1
    while True:
        term = mp.mpf(2) ** (2 * k - 1) * x ** (2**k - 1)
        total += term
        if term < mp.mpf(10) ** -45 * (1 + total):
            return total
        k += 1


def sigma(x) -> Real:
    return mp.mpf(x) + phi(x)


def estimator(z, c0, m):
    """Ertl's estimate from Z and the number of empty registers (floats or arrays)."""
    x = np.asarray(c0, dtype=float) / m
    ph = np.zeros_like(x)
    p = x * x
    w = 1.0
    for _ in range(60):
        ph = ph + w * p
        p = p * p
        w *= 2.0
    with np.errstate(divide="ignore"):
        return np.where(x >= 1.0, 0.0, ALPHA_INF * m * m / (np.asarray(z, dtype=float) + m * ph))


# ------------------------------------------------- one register, exact series

def _terms(lam: Real) -> int:
    """Number of register values to sum over: the law of M is centred
    near log2(lam), so the range grows with the load."""
    return 300 + (int(mp.ceil(mp.log(lam, 2))) if lam > 1 else 0)


def _moment(lam: Real, r: int, terms: int | None = None) -> Real:
    """E[2^(-r M)] = (1 - 2^-r) sum_{k>=0} 2^(-rk) exp(-lam 2^-k)."""
    terms = _terms(lam) if terms is None else terms
    return (1 - mp.mpf(2) ** -r) * mp.fsum(
        mp.mpf(2) ** (-r * k) * mp.exp(-lam * mp.mpf(2) ** -k) for k in range(terms))


def _g2(lam: Real, terms: int | None = None) -> Real:
    """G_2 = sum_{k>=0} u_k^2 exp(-u_k), u_k = lam 2^-k."""
    terms = _terms(lam) if terms is None else terms
    return mp.fsum((lam * mp.mpf(2) ** -k) ** 2 * mp.exp(-lam * mp.mpf(2) ** -k)
                   for k in range(terms))


@dataclass
class Constants:
    """Per-register constants of the overestimation bound (Theorem 4)."""

    lam: Real
    T: Real          # E[V] = F_1(lam) / (2 lam)
    x0: Real         # exp(-lam)
    a1: Real         # phi'(x0)
    c0: Real         # phi(x0) - a1 x0
    var_v: Real      # Var(V)
    cov_vn: Real     # Cov(V, N)

    @property
    def theta_star(self) -> Real:
        """The variance-optimal tilt, -Cov(V, N) / Var(N)."""
        return -self.cov_vn / self.lam

    def theta(self, tilt: float) -> Real:
        return tilt * self.theta_star

    def beta2(self, tilt: float = 0.0) -> Real:
        th = self.theta(tilt)
        return (self.var_v + th**2 * self.lam + 2 * th * self.cov_vn) / self.T**2

    def kappa(self, tilt: float = 0.0) -> Real:
        """(T - inf U) / T for 0 <= tilt <= 1 (then theta <= 1 + a1)."""
        th = self.theta(tilt)
        return (self.T - self.c0 + th * (self.lam - 1)) / self.T

    @property
    def centre_ratio(self) -> Real:
        """n-tilde / n = ALPHA_INF / (lam T) = 1 / (1 + theta_1(lam))."""
        return mp.mpf(ALPHA_INF) / (self.lam * self.T)


def constants(lam) -> Constants:
    lam = mp.mpf(lam)
    x0 = mp.exp(-lam)
    e1, e2 = _moment(lam, 1), _moment(lam, 2)
    a1, ph = dphi(x0), phi(x0)
    T = e1 + ph
    var_v = e2 - e1**2 + a1**2 * x0 * (1 - x0) + 2 * a1 * x0 * (1 - e1)
    cov_vn = -_g2(lam) / (2 * lam) - lam * a1 * x0
    return Constants(lam, T, x0, a1, ph - a1 * x0, var_v, cov_vn)


# -------------------------------------------------------------- Theorem 4

def _log_poisson_at_mean(n: int) -> float:
    """log P(Poisson(n) = n) for n >= 1.

    The direct formula -n + n log n - log n! subtracts numbers of order
    n log n and loses all digits for very large n. For n >= 50 this uses
    Stirling's series cut after a positive term, which bounds log n! from
    above to within 1/(1680 n^7). So cutting the series errs on the small
    side; floating point rounding, of relative size about 1e-16, can have
    either sign."""
    if n < 50:
        return -n + n * math.log(n) - math.lgamma(n + 1)
    # log(2 pi n) in two parts: n may be an integer above the float range
    return -(0.5 * (math.log(2 * math.pi) + math.log(n)) + 1 / (12 * n)
             - 1 / (360 * n**3) + 1 / (1260 * n**5))


def _log_poisson_pmf(k: np.ndarray, lam: float) -> np.ndarray:
    """log P(Poisson(lam) = k) for integers k >= 1 near lam.

    For k >= 50 it is written as k log(1 + d/k) - d - (log k! - k log k + k)
    with d = lam - k, and the last bracket comes from Stirling's series,
    so that no numbers of order lam log lam are subtracted."""
    k = np.asarray(k, dtype=float)
    direct = -lam + k * math.log(lam) - gammaln(k + 1)
    d = lam - k
    stirling = (0.5 * np.log(2 * math.pi * k) + 1 / (12 * k)
                - 1 / (360 * k**3) + 1 / (1260 * k**5))
    with np.errstate(divide="ignore", invalid="ignore"):    # in the branch not taken
        return np.where(k < 50, direct, k * np.log1p(d / k) - d - stirling)


def log_poisson_window(n: int, w: float, side: str) -> float:
    """ln of P(n <= Poisson(n) <= n + w) for side '+', or of
    P(n - w <= Poisson(n) <= n) for '-'. The logarithm is what the bounds
    use, and for very large n the mass of a short window is below the
    float range.

    The terms are built from the one at n by the ratios p(k+1)/p(k) =
    n/(k+1). A half-line (w = inf) is cut where the terms fall below
    e^-45 times the one at n, so the result errs on the small side. For
    n > 10^14 a half-line would take more than 10^8 terms, and the lower
    bound 1/2 of Lemma 7 is returned instead (the mass is about
    1/2 + 0.27 / sqrt(n) downwards and 1/2 + 0.13 / sqrt(n) upwards, so
    below 1/2 + 3e-8)."""
    if n == 0:
        return 0.0
    if w == math.inf and n > 10**14:
        return math.log(0.5)
    if n > 10**14 and w >= window_width(n) > 10**7:
        return math.log(0.3)      # Lemma 7 again: a window of this width has mass >= 3/10
    steps = int(w) if w != math.inf else None
    if side == "-":
        steps = n if steps is None else min(steps, n)
    nf = float(n) if n < 2**1023 else math.inf      # i / n is then zero to working precision
    total, base, start, chunk = 1.0, 0.0, 1, 1 << 20
    while steps is None or start <= steps:
        stop = start + chunk if steps is None else min(start + chunk, steps + 1)
        i = np.arange(start, stop, dtype=float)
        # log p(n+i) - log p(n+i-1) = -log(1 + i/n); downwards the step
        # from n-i+1 to n-i is log(1 - (i-1)/n).
        inc = -np.log1p(i / nf) if side == "+" else np.log1p(-(i - 1) / nf)
        off = base + np.cumsum(inc)
        total += float(np.exp(off).sum())
        base, start = float(off[-1]), stop
        if base < -45:
            break
    return _log_poisson_at_mean(n) + math.log(total)


def poisson_window(n: int, w: float, side: str) -> float:
    """The mass whose logarithm is `log_poisson_window`."""
    return math.exp(log_poisson_window(n, w, side))


def over_bound(eps: float, n: int, m: int, tilt: float = 1.0, w: float = 0,
               c: Constants | None = None) -> float:
    """Theorem 4: bound on P_n(E_hat >= (1 + eps) n-tilde)."""
    c = c or constants(mp.mpf(n) / m)
    if tilt == 0:
        w = math.inf
    shift = 0 if tilt == 0 else c.theta(tilt) * w / (m * c.T)
    e = mp.mpf(eps) / (1 + eps) - shift
    if e <= 0:
        return 1.0
    rate = m * e**2 / (2 * (c.beta2(tilt) + c.kappa(tilt) * e / 3))
    return min(1.0, _exp_up(-rate - log_poisson_window(n, w, "+")))


def over_bound_best(eps: float, n: int, m: int) -> float:
    c = constants(mp.mpf(n) / m)
    w2 = window_width(n)
    return min(over_bound(eps, n, m, 0.0, math.inf, c),
               over_bound(eps, n, m, 1.0, 0, c),
               over_bound(eps, n, m, 1.0, w2, c))


# ------------------------------------------- joint law of (N, M), as arrays

def joint_atoms(lam: float, need_n: bool = True):
    """Arrays (k, j, logp) over the atoms of (N, M) in the Poisson model.

    If need_n is False only the law of M is returned (k is None)."""
    jmax = 70 + max(0, int(math.log2(max(lam, 1.0))))
    j = np.arange(0, jmax + 1)
    if not need_n:
        cdf = np.exp(-lam * np.exp2(-j.astype(float)))
        # P(M = j) = cdf(j) - cdf(j-1) = -cdf(j) * expm1(-lam 2^-j)
        pm = -cdf * np.expm1(-lam * np.exp2(-j.astype(float)))
        pm[0] = math.exp(-lam)
        with np.errstate(divide="ignore"):
            return None, j, np.log(pm)
    lo = max(1, int(lam - 12 * math.sqrt(lam) - 60))
    hi = int(lam + 12 * math.sqrt(lam) + 60)
    k = np.arange(lo, hi + 1)
    kk, jj = np.meshgrid(k, j[1:], indexing="ij")
    logpk = _log_poisson_pmf(kk, lam)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = kk * np.log1p(-np.exp2(-jj.astype(float)))
        b = np.where(jj == 1, -np.inf, kk * np.log1p(-np.exp2(1.0 - jj)))
        logcond = a + np.log(-np.expm1(b - a))
    ks = np.concatenate([[0], kk.ravel()])
    js = np.concatenate([[0], jj.ravel()])
    lp = np.concatenate([[-lam], (logpk + logcond).ravel()])
    return ks, js, lp


@dataclass
class Linear:
    """A statistic sum_j [h(M_j) + theta (N_j - lam)] in the Poisson model,
    for a monotone h.

    The moment generating function is computed from the exact series of
    the paper (Section 14), with the tail of the series bounded from
    above, so Chernoff bounds built on it are upper bounds up to floating
    point rounding. `u` and `logp` list the atoms of (N, M) in a window
    around the mean of N; they are used for moments and for tests only.
    The window has about 24 sqrt(lam) values of N, so at large loads the
    atoms are not listed (`u` and `logp` are None) and the mean and the
    variance come from sums over the register values alone."""

    lam: float
    theta: float
    hj: np.ndarray      # h(0), ..., h(J)
    h_inf: float        # lim h(k)
    u: np.ndarray | None        # values of h(M) + theta (N - lam) on the atoms
    logp: np.ndarray | None

    def _register_moments(self) -> tuple[float, float]:
        """Mean and variance from the law of M and

            Cov(h(M), N) = lam [sum_{k>=1} h(k) 2^-k (2 c_{k-1} - c_k) - h(0) c_0],

        c_k = P(M <= k) = exp(-lam 2^-k), which follows from the series
        in log_mgf by differentiating at z = 1. The covariance does not
        change when a constant is added to h, and the mean is subtracted
        first."""
        lam = self.lam
        j = np.arange(len(self.hj), dtype=float)
        c = np.exp(-lam * np.exp2(-j))
        pm = -c * np.expm1(-lam * np.exp2(-j))
        pm[0] = c[0]
        mu = float(np.sum(pm * self.hj))
        hc = self.hj - mu
        var_h = float(np.sum(pm * hc**2))
        cov = lam * (float(np.sum(hc[1:] * np.exp2(-j[1:]) * (2 * c[:-1] - c[1:]))) - hc[0] * c[0])
        # theta (theta lam), since theta^2 alone can underflow
        return mu, var_h + self.theta * (self.theta * lam) + 2 * self.theta * cov

    @property
    def mean(self) -> float:
        if self.u is None:
            return self._register_moments()[0]
        return float(np.sum(np.exp(self.logp) * self.u))

    @property
    def var(self) -> float:
        if self.u is None:
            return self._register_moments()[1]
        p = np.exp(self.logp)
        mu = np.sum(p * self.u)
        return float(np.sum(p * (self.u - mu) ** 2))

    @property
    def sd(self) -> float:
        """Standard deviation. It is of order 1/lam at large loads, so
        the variance is below the smallest float from lam = 2^537, and a
        small theta squared can underflow before that. So the deviations
        are divided by the largest of them before they are squared. Used
        to scale the Chernoff search only."""
        if self.u is not None:
            p = np.exp(self.logp)
            dev = self.u - float(np.sum(p * self.u))
            a = float(np.max(np.abs(dev[p > 0]), initial=0.0))
            if a == 0:
                return 0.0
            return a * math.sqrt(float(np.sum(p * (np.where(p > 0, dev, 0.0) / a) ** 2)))
        lam = self.lam
        j = np.arange(len(self.hj), dtype=float)
        c = np.exp(-lam * np.exp2(-j))
        pm = -c * np.expm1(-lam * np.exp2(-j))
        pm[0] = c[0]
        hc = self.hj - float(np.sum(pm * self.hj))
        a = max(float(np.max(np.abs(hc[pm > 0]), initial=0.0)), abs(self.theta) * math.sqrt(lam))
        if a == 0:
            return 0.0
        # registers of probability zero carry no weight in either sum
        hc, th = np.where(pm > 0, hc, 0.0) / a, self.theta / a
        cov = lam * (float(np.sum(hc[1:] * np.exp2(-j[1:]) * (2 * c[:-1] - c[1:]))) - hc[0] * c[0])
        return a * math.sqrt(max(float(np.sum(pm * hc**2)) + th**2 * lam + 2 * th * cov, 0.0))

    def log_mgf(self, s: float, pad: float = 0.0) -> float:
        """ln E exp(s [h(M) + theta (N - lam)]), from
        E[z^N g(M)] = g(0) e^-lam + sum_{k>=1} g(k) e^{-lam + lam z (1 - 2^-k)} (1 - e^{-lam z 2^-k}).

        With z = e^x, x = s theta, and L = lam z, the right side times
        e^{-x lam} is e^{lam (e^x - 1 - x)} times

            g(0) e^-L + sum_{k>=1} g(k) e^{-L 2^-k} (1 - e^{-L 2^-k}),

        the mean of g(M) at load L. It is computed in this form: adding
        the exponents -lam + lam z (1 - 2^-k) directly loses every digit
        once lam is near 10^16.

        With pad > 0 the result is raised by an allowance for rounding:
        the exponent of every term of the sum is increased by pad times
        the size of the numbers it was computed from, and so is the
        common factor. A term that carries no weight in the sum then
        adds nothing, however large its exponent is."""
        lam = self.lam
        lz = s * self.theta
        if lz > 600:
            return math.inf
        load = lam * math.exp(lz)
        k = np.arange(1, len(self.hj))

        def log1mexp(x, logx):
            # ln(1 - e^-x); for x so small that it underflows, ln x
            with np.errstate(divide="ignore"):
                return np.where(x < 1e-290, logx, np.log(-np.expm1(-np.maximum(x, 1e-290))))

        # 2^-k is below the float range for k > 1074, which a load above
        # 2^1000 reaches: scale the load by 2^-k in one step instead
        lpw = np.ldexp(load, -k)
        logx = math.log(lam) + lz - k * math.log(2)
        l1 = log1mexp(lpw, logx)
        terms = s * self.hj[1:] - lpw + l1
        s_tail = max(s * self.hj[-1], s * self.h_inf)
        tail = s_tail + float(l1[-1])
        first = s * self.hj[0] - load
        common = lam * _expm1_minus(lz)
        if pad:
            rel = 1 + abs(lz)       # e^x carries the relative error of x times |x|
            # pad is a power of two, so multiplying it in first changes
            # nothing except that load * rel cannot overflow
            terms = terms + (pad + pad * np.abs(s * self.hj[1:]) + (pad * lpw) * rel + pad * np.abs(l1))
            tail += pad * (1 + abs(s_tail) + abs(float(l1[-1])))
            first += pad + pad * abs(s * self.hj[0]) + (pad * load) * rel
            common += pad * abs(common) * (1 + rel)
        total = logsumexp(np.concatenate([[first, tail], terms]))
        return float(total + common)

    def chernoff_upper(self, m: int, x: float) -> float:
        """ln of the Chernoff bound on P(sum_j U_j >= x), with an allowance
        for rounding (see `_exponent`)."""
        scale = 1.0 / max(self.sd, 1e-300)
        return _minimise(lambda t: self._exponent(m, x, t * scale))

    def chernoff_lower(self, m: int, x: float) -> float:
        """ln of the Chernoff bound on P(sum_j U_j <= x), with the same allowance."""
        scale = 1.0 / max(self.sd, 1e-300)
        return _minimise(lambda t: self._exponent(m, x, -t * scale))

    def _exponent(self, m: int, x: float, s: float) -> float:
        """-s x + m log_mgf(s), raised by an allowance for rounding.

        The exponent is a difference of terms of order m, each known to
        about one part in 10^16, so its error grows with m: at m = 2^56
        it is of order 10, which without an allowance gave bounds below
        the true probability. The allowance is ROUNDING times the size of
        the numbers that enter, weighted as in `log_mgf`. It is a margin,
        not a proved error bound. It grows in proportion to m, and it
        makes the bound trivial where the exponent itself is not much
        larger than m * ROUNDING: for m = 2^50 that is a deviation of a
        few standard errors."""
        return -s * x + ROUNDING * abs(s * x) + m * self.log_mgf(s, ROUNDING)

    def moment_scale(self, qmax: int = 80) -> float:
        """Smallest c with E[(U - EU)_+^q] <= q! Var c^(q-2) / 2 for 3 <= q <= qmax,
        on the listed atoms. This is a lower estimate of the constant c of
        Theorem 5, not a certificate: moments beyond qmax are not checked."""
        if self.u is None:
            raise ValueError("the atoms are not listed at this load")
        w = np.maximum(self.u - self.mean, 0.0)
        pos = w > 0
        lw, lp = np.log(w[pos]), self.logp[pos]
        v = self.var
        best = 0.0
        for q in range(3, qmax + 1):
            lmom = logsumexp(lp + q * lw)
            best = max(best, math.exp((lmom + math.log(2) - gammaln(q + 1) - math.log(v)) / (q - 2)))
        return best


def _minimise(f: Callable[[float], float]) -> float:
    """Minimum of a convex function on t >= 0, or 0 if that is smaller.

    The result is the smallest finite value of f that was computed. Every
    t >= 0 gives a valid Chernoff bound, so this is valid even where the
    search does not converge. f may be infinite for large t, and the
    search then meets inf - inf; such values are ignored."""
    best = 0.0

    def g(t: float) -> float:
        nonlocal best
        with np.errstate(invalid="ignore", over="ignore"):
            v = float(f(t))
        if math.isfinite(v):
            best = min(best, v)
        return v

    hi = 1.0
    while g(2 * hi) < g(hi) and hi < 1e12:
        hi *= 2
    # scipy itself subtracts the infinite values that g may return
    with np.errstate(invalid="ignore", over="ignore"):
        minimize_scalar(g, bounds=(0.0, 2 * hi), method="bounded",
                        options={"xatol": 1e-10 * hi})
    return best


def linear(lam: float, h: Callable[[np.ndarray], np.ndarray], theta: float = 0.0,
           h_inf: float | None = None) -> Linear:
    """h must be monotone. Its limit h_inf is taken to be h(4000) unless
    given, which is right for the functions used here: a constant plus
    multiples of 2^-k and of the indicator of k = 0."""
    lam = float(lam)
    jmax = 70 + max(0, int(math.log2(max(lam, 1.0))))
    hj = h(np.arange(0, jmax + 1)).astype(float)
    if h_inf is None:
        h_inf = float(h(np.array([4000]))[0])
    if theta != 0 and lam > ATOMS_MAX_LOAD:
        return Linear(lam, theta, hj, h_inf, None, None)
    k, j, lp = joint_atoms(lam, need_n=theta != 0)
    u = h(j).astype(float)
    if theta != 0:
        assert k is not None
        u = u + theta * (k - lam)
    return Linear(lam, theta, hj, h_inf, u, lp)


# ------------------------------------------------- empty registers (Lemma 11)

def _binomial_exponent(q: float, n: int, m: int, upper: bool) -> float:
    """ln of the bound exp(-m KL(q || p0)) of Lemma 11(a) on P_n(C0 >= m q)
    (upper) or P_n(C0 <= m q) (lower), with p0 = (1 - 1/m)^n; zero where
    q is on the wrong side of p0 and the bound does not apply.

    The two terms of the divergence nearly cancel when q is close to p0:
    at m = n = 2^58 with q one float above 1/e, floats gave m KL = 13.4
    for a true value of 3e-15. So it is computed with 100 digits from n,
    m and the float q, and rounded down a little."""
    with mp.workdps(100):
        qq = mp.mpf(q)
        p0 = mp.exp(n * mp.log1p(-mp.mpf(1) / m)) if m > 1 else mp.mpf(0)
        if (qq <= p0) if upper else (qq >= p0):
            return 0.0
        if qq <= 0:                     # lower side, C0 = 0: (1 - p0)^m
            return math.nextafter(float(m * mp.log1p(-p0)), math.inf)
        if qq >= 1:
            kl = -mp.log(p0) if p0 > 0 else mp.inf
        else:
            kl = (qq * (mp.log(qq) - n * mp.log1p(-mp.mpf(1) / m)) if p0 > 0 else mp.inf)
            if p0 > 0:
                kl += (1 - qq) * (mp.log1p(-qq) - mp.log1p(-p0))
        return -float(m * kl) * (1 - 1e-15)


def _empty_linear(lam: float) -> Linear:
    return linear(lam, lambda j: (j == 0).astype(float), theta=math.exp(-lam))


def empty_upper(q: float, n: int, m: int) -> float:
    """Lemma 11: bound on P_n(C0 >= m q). Minimum of the binomial (negative
    association) bound and the conditioned bound with theta = x0, w = 0.

    Zero is returned only if the event is impossible. A positive bound
    too small for a float comes back as the smallest positive float."""
    if n == 0:
        return 1.0 if q <= 1 else 0.0
    if Fraction(q) * m > m - 1:     # with n >= 1 at most m - 1 registers are empty
        return 0.0
    lam = n / m
    log_out = _binomial_exponent(q, n, m, upper=True)
    if lam < 50:
        cond = _empty_linear(lam).chernoff_upper(m, m * q) - log_poisson_window(n, 0, "-")
        log_out = min(log_out, cond)
    return _exp_up(min(log_out, 0.0))


def empty_lower(q: float, n: int, m: int) -> float:
    """Lemma 11: bound on P_n(C0 <= m q). Zeros are as in empty_upper."""
    if n == 0:
        return 1.0 if q >= 1 else 0.0
    if q < 0 or Fraction(q) * m < m - n:    # at least m - n registers are empty
        return 0.0
    lam = n / m
    log_out = _binomial_exponent(q, n, m, upper=False)
    if lam < 50:
        cond = _empty_linear(lam).chernoff_lower(m, m * q) - log_poisson_window(n, 0, "+")
        log_out = min(log_out, cond)
    return _exp_up(min(log_out, 0.0))


# -------------------------------------------------------------- Theorem 5

def under_bound(eps: float, n: int, m: int, a: float, x1: float,
                tilt: float = 1.0, w: float = 0) -> tuple[float, float, float]:
    """Theorem 5: the three terms bounding P_n(E_hat <= (1 - eps) n-tilde):
    (P(C0 > m x1), P(C0 < m a), chord term)."""
    lam = n / m
    c = constants(lam)
    T = float(c.T)
    pa, p1 = phi(a), phi(x1)
    slope = float((p1 - pa) / (mp.mpf(x1) - mp.mpf(a)))
    # phi is convex, so phi(x) - slope * x is largest at an end of [a, x1]:
    # with this constant the line is above phi there whatever the rounding
    # of the slope.
    const = math.nextafter(float(max(pa - slope * mp.mpf(a), p1 - slope * mp.mpf(x1))), math.inf)
    theta = float(c.theta(tilt))
    if tilt == 0:
        w = math.inf
    lin = linear(lam, lambda j: np.exp2(-j.astype(float)) + slope * (j == 0) + const, theta)
    d = m * T / (1 - eps)
    x = d - (0 if tilt == 0 else theta * w)
    main = _exp_up(min(0.0, lin.chernoff_upper(m, x) - log_poisson_window(n, w, "-")))
    left = empty_lower(a, n, m) if a > 0 else 0.0
    return empty_upper(x1, n, m), left, main


def under_bound_best(eps: float, n: int, m: int) -> float:
    """Minimise Theorem 5 over a small family of chords [a, x1] and the three
    standard choices of (tilt, w). Any choice gives a valid bound."""
    lam = n / m
    x0 = math.exp(-lam)
    chords = []
    etas = [0.05, 0.075, 0.1, 0.125, 0.15, 0.175, 0.2, 0.25, 0.3, 0.37, 0.45, 0.6, 0.8]
    # With many registers the fraction of empty ones stays within a few
    # standard deviations sd of x0, and a chord that is much wider gives
    # up more than a small eps allows. Add chords of z standard deviations.
    if 0 < x0 < 1:
        sd = math.sqrt(x0 * (1 - x0) / m)
        etas += [e for e in (z * sd / (x0 * lam) for z in (3, 4, 5, 6, 8, 10, 14, 20)) if e < 0.05]
    for eta in etas:
        x1 = math.exp(-lam * (1 - eta))
        chords += [(0.0, x1), (math.exp(-lam * (1 + eta)), x1)]
    chords += [(0.0, x1) for x1 in (1 / 16, 1 / 4, 1 / 2) if x1 > x0]
    w2 = window_width(n)
    best = 1.0
    for a, x1 in chords:
        if not (x1 > 1e-12 and a < x1 < 1):
            continue
        for tilt, w in ((0.0, math.inf), (1.0, 0), (1.0, w2)):
            best = min(best, sum(under_bound(eps, n, m, a, x1, tilt, w)))
    return min(best, corollary4(eps, n, m))


def corollary4(eps: float, n: int, m: int) -> float:
    """Corollary 4: the closed form of Theorem 5 for n >= 8m, and 1.0
    where it does not apply. It needs no numerical search, so it holds at
    any size."""
    if n < 8 * m or not 0 < eps < 1:
        return 1.0
    eta = mp.mpf(eps) / (1 - mp.mpf(eps)) - mp.mpf("2.35e-4")
    if eta <= 0:
        return 1.0
    main = mp.log(2) - m * eta**2 / (2 * (mp.mpf("1.0851") + mp.mpf("3.145") * eta))
    empty = -(mp.mpf(n) - mp.mpf("3.78") * m) / 16
    top = max(main, empty)
    return _exp_up(min(mp.mpf(0), top + mp.log(mp.exp(main - top) + mp.exp(empty - top))))
