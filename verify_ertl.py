"""Numerical checks of every step of the analysis of Ertl's estimator.

Results are numbered as in the paper (paper/paper.tex).

Most checks are a safeguard against slips. Check 5 is different: it is the
computer-assisted part of Lemma 10, an enclosure of beta_f^2 and beta_E^2
over a range of loads in exact integer interval arithmetic (class Iv),
and the proof relies on it.

    python3 verify_ertl.py            # everything (about two minutes)
    python3 verify_ertl.py --quick    # skips the interval enclosure
"""

from __future__ import annotations

import argparse
import itertools
import math
import sys
import warnings

from fractions import Fraction

import mpmath as mp
import numpy as np
from scipy.special import gammaln

import hllertl as he

failures: list[str] = []


def check(name: str, ok: bool, detail: str = "") -> None:
    print(f"  {'ok  ' if ok else 'FAIL'} {name}{'  ' + detail if detail else ''}")
    if not ok:
        failures.append(name)


LOADS = [1e-4, 1e-2, 0.1, 0.3, 1.0, 2.0, 3.5, 5.0, 8.0, 13.0, 40.0, 1000.0]


# ---------------------------------------------------------------- dyadic sums

def dyadic(lam, r, part):
    """G_r (k >= 0), H_r (k < 0) or F_r of Lemma 8, at 40 digits."""
    lam = mp.mpf(lam)
    term = lambda k: (lam * mp.mpf(2) ** -k) ** r * mp.exp(-lam * mp.mpf(2) ** -k)
    g = mp.fsum(term(k) for k in range(0, 400))
    h = mp.fsum(term(-j) for j in range(1, 200))
    return {"G": g, "H": h, "F": g + h}[part]


def check_identities() -> None:
    print("1. Lemma 8: identities for one register in the Poisson model")
    worst = mp.mpf(0)
    for lam in LOADS:
        c = he.constants(lam)
        l = c.lam
        G1, G2 = dyadic(l, 1, "G"), dyadic(l, 2, "G")
        H1, H2 = dyadic(l, 1, "H"), dyadic(l, 2, "H")
        F1, F2 = G1 + H1, G2 + H2
        rel = lambda a, b: abs(a - b) / max(abs(b), mp.mpf(10) ** -60)
        errs = [
            rel(l * he.phi(c.x0), H1 / 2),
            rel(l**2 * c.x0 * c.a1, H2 / 2),
            rel(c.T, F1 / (2 * l)),
            rel(c.cov_vn, -F2 / (2 * l)),
            rel(c.theta_star, F2 / (2 * l**2)),
            rel(c.beta2(1) * F1**2,
                3 * G2 - G1**2 + H2**2 * mp.expm1(l) / l**2 + 4 * H2 * (1 - G1 / (2 * l)) - F2**2 / l),
            rel(c.beta2(0) - c.beta2(1), F2**2 / (F1**2 * l)),
            rel(c.kappa(1), (G1 + F2 - G2 / l) / F1),
            rel(c.kappa(0), (G1 + H2 / l) / F1),
        ]
        worst = max(worst, max(errs))
    check("closed forms agree with the series", worst < mp.mpf(10) ** -25, f"max rel. error {mp.nstr(worst, 3)}")

    # the same constants from the joint law of (N, M), an independent computation
    worst = 0.0
    for lam in [0.05, 0.3, 1.0, 2.0, 5.0, 13.0]:
        c = he.constants(lam)
        x0, a1, ph = float(c.x0), float(c.a1), float(he.phi(c.x0))
        for tilt in (0.0, 0.5, 1.0):
            lin = he.linear(lam, lambda j: np.exp2(-j.astype(float)) + a1 * ((j == 0) - x0) + ph,
                            float(c.theta(tilt)))
            T = float(c.T)
            worst = max(worst, abs(lin.mean / T - 1), abs(lin.var / T**2 / float(c.beta2(tilt)) - 1))
            inf_u = float(c.T - c.kappa(tilt) * c.T)
            if lin.u.min() < inf_u - 1e-9 * T:
                worst = 1.0
    check("mean, variance and lower bound of U from the joint law", worst < 1e-7, f"max rel. error {worst:.1e}")

    worst = mp.mpf(0)
    for lam in LOADS:
        th1 = mp.mpf(he.ALPHA_INF) / (mp.mpf(lam) * he.constants(lam).T) - 1
        worst = max(worst, abs(th1))
    check("centre: |n-tilde / n - 1| <= 1e-5", worst <= mp.mpf("1e-5"), f"max {mp.nstr(worst, 3)}")


# ------------------------------------------------------------ transfer lemma

def check_transfer() -> None:
    print("2. Lemma 7: Poisson windows")
    worst_point, worst_half, worst_win = math.inf, math.inf, math.inf
    for n in list(range(1, 400)) + [10**3, 10**4, 10**5, 10**6]:
        ks_all = np.arange(0, n + int(12 * math.sqrt(n)) + 80)
        logp = -n + ks_all * math.log(n) - gammaln(ks_all + 1)
        p = np.exp(logp)
        worst_point = min(worst_point, p[n] * math.e * math.sqrt(n))
        worst_half = min(worst_half, p[n:].sum(), p[: n + 1].sum())
        w = math.ceil(2 * math.sqrt(n)) - 1
        worst_win = min(worst_win, p[n: n + w + 1].sum(), p[max(0, n - w): n + 1].sum())
    check("P(N = n) >= 1 / (e sqrt n)", worst_point >= 1, f"min ratio {worst_point:.4f}")
    check("P(N >= n) >= 1/2 and P(N <= n) >= 1/2", worst_half >= 0.5, f"min {worst_half:.4f}")
    check("windows of width ceil(2 sqrt n) - 1 have mass >= 3/10", worst_win >= 0.3, f"min {worst_win:.4f}")


# ----------------------------------------------------- exact small sketches

def exact_law(n: int, m: int, kmax: int = 16):
    """Exact joint law of the registers for n items, ranks capped at kmax.
    Returns (D values, probabilities) with D = Z + m phi(C0/m)."""
    ks = np.arange(0, kmax + 1)
    phis = [float(he.phi(mp.mpf(c) / m)) if c < m else math.inf for c in range(m + 1)]
    d_vals, probs = [], []
    for counts in itertools.product(range(n + 1), repeat=m):
        if sum(counts) != n:
            continue
        logw = gammaln(n + 1) - sum(gammaln(c + 1) for c in counts) - n * math.log(m)
        per = []
        for c in counts:
            if c == 0:
                pm = np.zeros(kmax + 1)
                pm[0] = 1.0
            else:
                cdf = (1 - np.exp2(-ks.astype(float))) ** c
                cdf[-1] = 1.0
                pm = np.diff(np.concatenate([[0.0], cdf]))
            per.append(pm)
        for regs in itertools.product(range(kmax + 1), repeat=m):
            pr = math.exp(logw)
            for j, r in enumerate(regs):
                pr *= per[j][r]
                if pr == 0.0:
                    break
            if pr == 0.0:
                continue
            c0 = sum(1 for r in regs if r == 0)
            d_vals.append(sum(2.0 ** -r for r in regs) + m * phis[c0])
            probs.append(pr)
    return np.array(d_vals), np.array(probs)


def register_atoms(lam: float, nmax: int = 45, kmax: int = 30):
    """Atoms (N, M, prob) of one Poisson-model register, N <= nmax, ranks capped at kmax."""
    ns, ms, ps = [0], [0], [math.exp(-lam)]
    ks = np.arange(0, kmax + 1)
    for c in range(1, nmax + 1):
        cdf = (1 - np.exp2(-ks.astype(float))) ** c
        cdf[-1] = 1.0
        pm = np.diff(np.concatenate([[0.0], cdf]))
        pn = math.exp(-lam + c * math.log(lam) - gammaln(c + 1))
        for k in range(1, kmax + 1):
            ns.append(c)
            ms.append(k)
            ps.append(pn * pm[k])
    return np.array(ns), np.array(ms), np.array(ps)


def check_exact() -> None:
    print("3. Theorems 4 and 5 against exact probabilities (tiny sketches)")
    # Ranks are capped at kmax, which can only raise D, by at most m 2^-kmax.
    # So P(D >= d) is over-counted, and P(D <= d) is over-counted once d is
    # raised by m 2^-kmax: both comparisons below are against upper enclosures.
    worst_over, worst_under, nontrivial = 0.0, 0.0, 0
    for n, m in [(1, 2), (2, 2), (5, 2), (3, 3), (6, 3)]:
        kmax = 12 if m == 3 else 16
        d, p = exact_law(n, m, kmax=kmax)
        assert abs(p.sum() - 1) < 1e-9
        c = he.constants(mp.mpf(n) / m)
        T = float(c.T)
        for eps in (0.05, 0.2, 0.5, 1.0, 3.0):
            exact = p[d <= m * T / (1 + eps) + m * 2.0 ** -kmax].sum()
            for tilt, w in ((0.0, math.inf), (1.0, 0), (0.5, 0), (1.0, 2)):
                worst_over = max(worst_over, exact - he.over_bound(eps, n, m, tilt, w, c))
        for eps in (0.05, 0.2, 0.5, 0.8):
            exact = p[d >= m * T / (1 - eps) * (1 - 1e-12)].sum()
            x0 = math.exp(-n / m)
            for a, x1 in ((0.0, min(0.99, 2 * x0)), (x0 / 2, (1 + x0) / 2), (0.0, 0.999)):
                for tilt, w in ((0.0, math.inf), (1.0, 0), (1.0, 1)):
                    b = sum(he.under_bound(eps, n, m, a, x1, tilt, w))
                    nontrivial += b < 1
                    worst_under = max(worst_under, exact - b)
    check("overestimation bound >= exact probability (bounds are trivial at this size)",
          worst_over <= 1e-9, f"max excess {worst_over:.1e}")
    check("underestimation bound >= exact probability", worst_under <= 1e-9 and nontrivial > 0,
          f"max excess {worst_under:.1e}, {nontrivial} bounds below 1")

    # The two steps of the proof of Theorem 4 separately, for m = 2, where the
    # Poisson model can be enumerated: (i) transfer, (ii) Bennett.
    worst_i, worst_ii, strict = -math.inf, -math.inf, 0
    m, kmax = 2, 30
    for n in (1, 2, 5):
        lam = n / m
        c = he.constants(mp.mpf(n) / m)
        T, x0, a1, ph = float(c.T), float(c.x0), float(c.a1), float(he.phi(c.x0))
        ns, ms, ps = register_atoms(lam, kmax=kmax)
        d16, p16 = exact_law(n, m, kmax=16)
        for tilt, w in ((0.0, math.inf), (1.0, 0), (0.5, 1), (1.0, 3)):
            theta = float(c.theta(tilt))
            u = np.exp2(-ms.astype(float)) + a1 * ((ms == 0) - x0) + ph + theta * (ns - lam)
            su = (u[:, None] + u[None, :]).ravel()
            pp = (ps[:, None] * ps[None, :]).ravel()
            for eps in (0.2, 0.5, 1.0, 3.0, 10.0):
                dthr = m * T / (1 + eps)
                shift = 0.0 if tilt == 0 else theta * w
                ew = eps / (1 + eps) - shift / (m * T)
                if ew <= 0:
                    continue
                # Capping ranks raises U and D. So pb_lo <= P(B) <= pb_hi, and
                # pa_lo <= P_n(A) <= pa_hi. Each inequality is tested with the
                # enclosure that makes it harder to pass.
                pb_hi = pp[su <= dthr + shift + m * 2.0 ** -kmax].sum() + (1 - pp.sum())
                pb_lo = pp[su <= dthr + shift].sum()
                pa_hi = p16[d16 <= dthr + m * 2.0 ** -16].sum()
                rate = m * ew**2 / (2 * (float(c.beta2(tilt)) + float(c.kappa(tilt)) * ew / 3))
                worst_i = max(worst_i, pa_hi * he.poisson_window(n, w, "+") - pb_lo)
                worst_ii = max(worst_ii, pb_hi - math.exp(-rate))
                strict += pb_lo > 0
    check("m = 2, step (i): P_n(A) pi <= P(B) in the Poisson model", worst_i <= 1e-9, f"max excess {worst_i:.1e}")
    check("m = 2, step (ii): P(B) <= exp(-rate), a non-trivial bound", worst_ii <= 1e-9 and strict > 0,
          f"max excess {worst_ii:.1e}, {strict} cases with P(B) > 0")


# ------------------------------------------------------------------ Bennett

def occupancy(n: int, m: int) -> list[Fraction]:
    """Exact law of the number of empty registers after n items."""
    p = [Fraction(0)] * m + [Fraction(1)]
    for _ in range(n):
        q = [Fraction(0)] * (m + 1)
        for e in range(m + 1):
            if p[e]:
                q[e] += p[e] * Fraction(m - e, m)
                if e:
                    q[e - 1] += p[e] * Fraction(e, m)
        p = q
    return p


def check_empty() -> None:
    """Lemma 11 as the scripts evaluate it, on both sides of every atom."""
    worst, zeros, count = 0.0, 0, 0
    for n, m in [(1, 1), (3, 2), (5, 8), (8, 8), (20, 8), (40, 12), (12, 40), (1, 30), (60, 30)]:
        p = occupancy(n, m)
        for c in range(m + 1):
            for q in (c / m, (c - 0.5) / m, (c + 0.5) / m, c / m - 1e-12, c / m + 1e-12):
                up = float(sum(p[e] for e in range(m + 1) if e >= Fraction(q) * m))
                lo = float(sum(p[e] for e in range(m + 1) if e <= Fraction(q) * m))
                bu, bl = he.empty_upper(q, n, m), he.empty_lower(q, n, m)
                worst = max(worst, up - bu, lo - bl)
                zeros += (bu == 0 and up > 0) + (bl == 0 and lo > 0)
                count += 2
    check("bounds on the number of empty registers >= exact probability",
          worst <= 1e-12 and zeros == 0, f"max excess {worst:.1e} in {count} cases")


def check_regressions() -> None:
    """Inputs on which earlier versions of hllertl.py returned a wrong or
    a useless value because of rounding. The expected values come from
    independent high-precision evaluations."""
    print("3b. Numerical evaluation at extreme sizes")
    m = 2**58
    v = he.empty_upper(math.nextafter(math.exp(-1), 1.0), m, m)
    check("m = n = 2^58, threshold one float above 1/e: Lemma 11 bound within 1e-12 of 1",
          1 - 1e-12 <= v <= 1, f"{v:.16f}")
    v = he.under_bound_best(0.1, 2**54, 1024)
    check("m = 1024, n = 2^54, eps = 0.1: the search gives a bound in [0.0087, 0.0089]",
          0.0087 <= v <= 0.0089, f"{v:.6f} (Corollary 4 alone: {he.corollary4(0.1, 2**54, 1024):.5f})")
    v = he.under_bound_best(1e-11, 64 * 2**56, 2**56)
    check("m = 2^56, n = 64 m, eps = 1e-11: the bound is trivial", v == 1.0)
    v = he.poisson_window(2**51, 10, "+")
    check("n = 2^51: mass of the window [n, n + 10] is 9.2478e-8", abs(v / 9.2477879212e-8 - 1) < 1e-9, f"{v:.10e}")
    v = [he.under_bound_best(0.1, 2**e, 1024) for e in (1022, 1026)]
    check("m = 1024, n = 2^1022 and 2^1026: no overflow, same bound as at n = 2^54",
          all(0.0087 <= x <= 0.0089 for x in v))
    v = [he.under_bound_best(0.1, 1024 * 2**e, 1024) for e in (537, 600, 900)]
    check("m = 1024, n/m = 2^537, 2^600 and 2^900 (the variance underflows): same bound",
          all(0.0087 <= x <= 0.0089 for x in v))
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        v = he.under_bound_best(0.5, 2**1033, 1024)
    check("m = 1024, n = 2^1033, eps = 0.5: a bound below 1e-100 and no warning", 0 < v < 1e-100, f"{v:.3e}")
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        v = [he.empty_upper(0.9985, 2, 1024), he.under_bound_best(0.1, 2, 1024)]
    check("m = 1024, n = 2: the same values as before and no warning",
          abs(v[0] - 0.4877477214) < 1e-9 and abs(v[1] - 0.9941776352) < 1e-9, f"{v[0]:.10f}, {v[1]:.10f}")
    lin = he.linear(2.0**400, lambda j: np.exp2(-j.astype(float)), theta=2.0**-550)
    check("load 2^400, theta = 2^-550: standard deviation 2^-350 and variance 2^-700",
          abs(lin.sd / 2.0**-350 - 1) < 1e-9 and abs(lin.var / 2.0**-700 - 1) < 1e-9, f"{lin.sd:.6e}")


def check_bennett() -> None:
    print("4. Proof of Theorem 4: Bennett's bound for the tilted summand")
    worst = -math.inf
    for lam in [0.05, 0.3, 1.0, 2.0, 5.0, 13.0]:
        c = he.constants(lam)
        x0, a1, ph, T = float(c.x0), float(c.a1), float(he.phi(c.x0)), float(c.T)
        for tilt in (0.0, 1.0):
            lin = he.linear(lam, lambda j: np.exp2(-j.astype(float)) + a1 * ((j == 0) - x0) + ph,
                            float(c.theta(tilt)))
            v, b = float(c.beta2(tilt)) * T**2, float(c.kappa(tilt)) * T
            for s in np.geomspace(1e-3, 1e3, 25) / b:
                lhs = lin.log_mgf(-s) + s * T
                rhs = v / b**2 * (math.exp(s * b) - 1 - s * b) if s * b < 600 else math.inf
                worst = max(worst, lhs - rhs)
    check("ln E exp(-s(U - T)) <= (v / b^2)(e^{sb} - 1 - sb)", worst <= 1e-9, f"max excess {worst:.1e}")


# ------------------------------------------------ Lemma 10, interval arithmetic

# Interval arithmetic for the computer-assisted part of Lemma 10.
#
# mpmath's interval module does not guarantee outward rounding of exp, so
# the enclosure uses its own arithmetic: numbers are integers scaled by
# 2^PREC, every operation rounds the lower endpoint down and the upper
# endpoint up with exact integer arithmetic, and exp(-x) is enclosed
# between consecutive partial sums of its alternating Taylor series.

PREC = 160
ONE = 1 << PREC


def _fl(num: int, den: int) -> int:
    return num // den


def _ce(num: int, den: int) -> int:
    return -((-num) // den)


class Iv:
    """A closed interval [lo, hi] / 2^PREC with integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def of(x) -> "Iv":
        """Exact enclosure of a Python float, int or Fraction."""
        f = Fraction(x)
        return Iv(_fl(f.numerator * ONE, f.denominator), _ce(f.numerator * ONE, f.denominator))

    @staticmethod
    def span(a, b) -> "Iv":
        return Iv(Iv.of(a).lo, Iv.of(b).hi)

    def __add__(self, o):
        o = o if isinstance(o, Iv) else Iv.of(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, Iv) else Iv.of(o)
        return self + (-o)

    def __mul__(self, o):
        o = o if isinstance(o, Iv) else Iv.of(o)
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(_fl(min(ps), ONE), _ce(max(ps), ONE))

    def __truediv__(self, o):
        o = o if isinstance(o, Iv) else Iv.of(o)
        assert o.lo > 0, "division by an interval that is not positive"
        cands_lo = [_fl(self.lo * ONE, o.lo), _fl(self.lo * ONE, o.hi)]
        cands_hi = [_ce(self.hi * ONE, o.lo), _ce(self.hi * ONE, o.hi)]
        return Iv(min(cands_lo), max(cands_hi))

    def upper(self) -> float:
        """The upper endpoint as a float, for display only (not a certificate)."""
        return float(Fraction(self.hi, ONE))


def _exp_neg_scalar(x: int, upper: bool) -> int:
    """A lower (or upper) bound for exp(-x / 2^PREC) * 2^PREC, x >= 0."""
    assert x >= 0
    r = max(0, x.bit_length() - PREC + 8)          # y = x / 2^r <= 2^-8
    # enclose y: for an upper bound on exp(-y) take y small, and conversely
    y = (x >> r) if upper else -((-x) >> r)
    # alternating series with decreasing terms: S_{2i+1} <= exp(-y) <= S_{2i}
    terms = 26 if upper else 27                     # last index even / odd
    total, term_lo, term_hi = 0, ONE, ONE           # term = y^j / j!
    for jdx in range(terms + 1):
        if jdx > 0:
            term_lo = _fl(term_lo * y, ONE * jdx)
            term_hi = _ce(term_hi * y, ONE * jdx)
        if jdx % 2 == 0:
            total += term_hi if upper else term_lo
        else:
            total -= term_lo if upper else term_hi
    total = max(total, 0)
    for _ in range(r):                               # exp(-x) = exp(-y)^(2^r)
        total = _ce(total * total, ONE) if upper else _fl(total * total, ONE)
    return total


def exp_neg(x: Iv) -> Iv:
    """Enclosure of exp(-x) for an interval x >= 0."""
    return Iv(_exp_neg_scalar(x.hi, upper=False), _exp_neg_scalar(x.lo, upper=True))


def enclose(lo: float, hi: float):
    """Enclosures of (beta_f^2, beta_E^2) for lam in [lo, hi]."""
    lam = Iv.span(lo, hi)
    K = 48
    G1 = G2 = Iv(0, 0)
    for k in range(K + 1):
        u = Iv(lam.lo >> k, -((-lam.hi) >> k))       # lam 2^-k, exact up to rounding outwards
        e = exp_neg(u)
        G1 = G1 + u * e
        G2 = G2 + u * u * e
    # tails: sum_{k>K} u_k^r exp(-u_k) lies in [0, sum_{k>K} u_k^r] = [0, lam^r 2^(-rK) / (2^r - 1)]
    uK = Iv(0, -((-lam.hi) >> K))
    G1 = G1 + uK
    G2 = G2 + Iv(0, _ce((uK * uK).hi, 3))
    H1 = H2 = Iv(0, 0)
    j = 1
    while True:
        u = Iv(lam.lo << j, lam.hi << j)
        e = exp_neg(u)
        H1 = H1 + u * e
        H2 = H2 + u * u * e
        if u.lo >= 200 * ONE:
            break
        j += 1
    # The remaining terms x^r exp(-x), x = lam 2^j' >= 400, decrease by a factor
    # below 4 exp(-400) from one to the next, so their sum is below 1e-160.
    rest = Iv(0, _ce(ONE, 10**40))
    H1, H2 = H1 + rest, H2 + rest
    F1, F2 = G1 + H1, G2 + H2
    exp_lam_minus_1 = Iv(ONE, ONE) / exp_neg(lam) - 1
    bf = (G2 * 3 - G1 * G1 + H2 * H2 * exp_lam_minus_1 / (lam * lam)
          + H2 * 4 * (Iv(ONE, ONE) - G1 / (lam * 2)) - F2 * F2 / lam) / (F1 * F1)
    be = bf + F2 * F2 / (lam * F1 * F1)
    return bf, be


def check_uniform(quick: bool) -> None:
    print("5. Lemma 10: uniform constants")
    # analytic part, lam >= 8
    ln2 = mp.log(2)
    F1lo, F1hi = (1 - mp.mpf("9.9e-6")) / ln2, (1 + mp.mpf("9.9e-6")) / ln2
    F2lo, F2hi = (1 - mp.mpf("9.02e-5")) / ln2, (1 + mp.mpf("9.02e-5")) / ln2
    H1_8, H2_8 = dyadic(8, 1, "H"), dyadic(8, 2, "H")
    num = 3 * F2hi - (F1lo - H1_8) ** 2 + mp.mpf("16.001") * 64 * mp.exp(-24) + 4 * H2_8
    check("lam >= 8: beta_E^2 <= 1.0798", num / F1lo**2 <= mp.mpf("1.0798"), mp.nstr(num / F1lo**2, 8))
    check("H_1(8) <= 1.81e-6, H_2(8) <= 2.89e-5", H1_8 <= mp.mpf("1.81e-6") and H2_8 <= mp.mpf("2.89e-5"))
    check("H_2(lam) <= 4.0001 lam^2 exp(-2 lam) at lam = 8",
          H2_8 <= mp.mpf("4.0001") * 64 * mp.exp(-16))
    check("kappa_f <= 1 + F_2 / F_1 <= 2.000101", 1 + F2hi / F1lo <= mp.mpf("2.000101"))
    H2_5 = dyadic(5, 2, "H")
    check("lam >= 5: kappa_E <= 1 + H_2(5) / (5 F_1) <= 1.00063",
          1 + H2_5 / (5 * F1lo) <= mp.mpf("1.00063"), mp.nstr(1 + H2_5 / (5 * F1lo), 8))
    # analytic part, lam <= 0.15
    small = (4 * mp.mpf("0.15") ** 2 + F2hi**2 * mp.exp(mp.mpf("0.15")) / 2 + 4 * F2hi * mp.mpf("0.15")) / F1lo**2
    check("lam <= 0.15: beta_f^2 <= 1.08 (crude bound)", small <= mp.mpf("1.08"), mp.nstr(small, 6))
    # grid values, for information
    grid = np.geomspace(1e-6, 1e6, 241)
    bf = [float(he.constants(l).beta2(1)) for l in grid]
    kf = [float(he.constants(l).kappa(1)) for l in grid]
    check("grid: beta_f^2 in [0.499, 1.08], kappa_f in [0.999, 2.0002]",
          0.499 <= min(bf) and max(bf) <= 1.08 and 0.999 <= min(kf) and max(kf) <= 2.0002,
          f"beta_f^2 in [{min(bf):.4f}, {max(bf):.4f}], kappa_f in [{min(kf):.4f}, {max(kf):.4f}]")
    if quick:
        print("  (interval enclosure skipped)")
        return
    # self-test of the interval arithmetic against 70-digit values
    ok = True
    with mp.workdps(70):
        for x in (1e-9, 0.3, 1.0, 7.25, 80.0, 399.0):
            e = exp_neg(Iv.of(x))
            true = mp.exp(-mp.mpf(x)) * ONE
            ok &= e.lo <= true <= e.hi and (e.hi - e.lo) <= 2**60
        for lam0 in (0.15, 1.0, 5.0, 8.0):
            bf_iv, be_iv = enclose(lam0, lam0)
            c = he.constants(mp.mpf(lam0))
            ok &= bf_iv.lo <= c.beta2(1) * ONE <= bf_iv.hi and be_iv.lo <= c.beta2(0) * ONE <= be_iv.hi
            ok &= (bf_iv.hi - bf_iv.lo) <= 2**125      # width below 2^-35
    check("interval arithmetic encloses 70-digit reference values at test points", bool(ok))
    lo, worst_f, count = 0.15, 0, 0
    while lo < 8.0:
        hi = min(lo * 1.001, 8.0)
        worst_f = max(worst_f, enclose(lo, hi)[0].hi)
        lo = hi
        count += 1
    # The comparison is between integers, so no floating-point rounding enters.
    check(f"rigorous enclosure on [0.15, 8] ({count} intervals): beta_f^2 <= 0.9631",
          worst_f * 10000 <= 9631 * ONE, f"sup of upper endpoints, rounded up, {-(-worst_f * 100000 // ONE) / 100000:.5f}")
    lo, worst_e, count = 5.0, 0, 0
    while lo < 8.0:
        hi = min(lo * 1.00005, 8.0)
        worst_e = max(worst_e, enclose(lo, hi)[1].hi)
        lo = hi
        count += 1
    check(f"rigorous enclosure on [5, 8] ({count} intervals): beta_E^2 <= 1.0817",
          worst_e * 10000 <= 10817 * ONE, f"sup of upper endpoints, rounded up, {-(-worst_e * 100000 // ONE) / 100000:.5f}")


# ---------------------------------------------------------------- Corollary 4

def check_cor4() -> None:
    print("6. Corollary 4: constants for n >= 8m")
    x1 = mp.mpf(1) / 16
    rho = he.phi(x1) / x1
    check("rho = phi(1/16) / (1/16) <= 0.062989", rho <= mp.mpf("0.062989"), mp.nstr(rho, 10))
    ok_b, ok_k, ok_d, ok_dom = True, True, True, True
    wb = wk = wd = 0.0
    for lam in [8.0, 8.5, 9.3, 11.0, 16.0, 23.0, 64.0, 1000.0]:
        c = he.constants(lam)
        lin = he.linear(lam, lambda j: np.exp2(-j.astype(float)) + float(rho) * (j == 0))
        lT = lam * float(c.T)
        ey, var = lam * lin.mean, lam**2 * lin.var
        beta4 = var / lT**2
        mu2, s2 = ey / (1 + float(rho)), var / (1 + float(rho)) ** 2
        cpp = max(1.0, 2 * math.exp(-mu2) / s2 + 1 / 11)
        kappa4 = cpp * (1 + float(rho)) / lT
        delta = ey / lT - 1
        wb, wk, wd = max(wb, beta4), max(wk, kappa4), max(wd, delta)
        ok_b &= beta4 <= 1.0851
        ok_k &= kappa4 <= 3.145
        ok_d &= 0 <= delta <= 2.35e-4
        # exponential domination of Y'' = lam h(M) / (1 + rho)
        y = lam * lin.u / (1 + float(rho))
        p = np.exp(lin.logp)
        for u in np.linspace(0.01, lam, 400):
            ok_dom &= p[y >= u].sum() <= math.exp(-u) * (1 + 1e-12)
    check("beta_4^2 <= 1.0851", ok_b, f"max {wb:.5f}")
    check("kappa_4 <= 3.145", ok_k, f"max {wk:.4f}")
    check("0 <= delta <= 2.35e-4", ok_d, f"max {wd:.2e}")
    check("P(Y'' >= u) <= exp(-u)", ok_dom)
    e = np.linspace(2.5e-4, 0.999, 2000)
    b = 2.5e-4
    lhs_under = (e - b) ** 2 / (2 * (1.0851 + 3.145 * (e - b)))
    lhs_over = (e - b) ** 2 / (2 * (1 + e) * (1.083 * (1 + e) + 0.334 * e))
    rhs = (e - b) ** 2 / (2.2 * (1 + 1.45 * e) ** 2)
    check("both exponents >= (eps - b)^2 / (2.2 (1 + 1.45 eps)^2)",
          bool(np.all(lhs_under >= rhs - 1e-15) and np.all(lhs_over >= rhs - 1e-15)))
    check("ln 16 + 1 <= 3.78, and (8 - 3.78) / 16 >= 0.2637 exceeds the main exponent",
          math.log(16) + 1 <= 3.78 and (8 - 3.78) / 16 >= 0.2637 and 0.2637 >= rhs.max())
    check("2 (1 + e)(1.083 (1 + e) + 0.334 e) = 2.166 + 5 e + 2.834 e^2 <= 2.2 (1 + 1.45 e)^2",
          bool(np.all(2.166 + 5 * e + 2.834 * e**2 <= 2.2 * (1 + 1.45 * e) ** 2)))


# ---------------------------------------------------------------- Proposition 1

def tau(x: float) -> float:
    if x in (0.0, 1.0):
        return 0.0
    z, y = 1 - x, 1.0
    while True:
        x = math.sqrt(x)
        zp = z
        y *= 0.5
        z -= (1 - x) ** 2 * y
        if zp == z:
            return z / 3


def check_cap() -> None:
    print("7. Proposition 1: capped registers")
    ys = np.concatenate([np.linspace(0, 1, 2001), np.geomspace(1e-12, 1e-3, 50)])
    ok = all(-1e-15 <= tau(1 - y) <= y / 3 + 1e-15 for y in ys)
    check("0 <= tau(1 - y) <= y / 3", ok)
    rng = np.random.default_rng(7)
    worst = 0.0
    for _ in range(2000):
        m, q = int(rng.choice([4, 16, 64])), int(rng.integers(2, 9))
        n = int(rng.integers(1, m * 2 ** (q + 2)))
        counts = rng.multinomial(n, np.full(m, 1 / m))
        reg = np.where(counts > 0, np.ceil(-np.log2(-np.expm1(np.log(rng.random(m)) / np.maximum(counts, 1)))), 0)
        reg = np.maximum(reg, np.minimum(counts, 1))
        c0 = int((reg == 0).sum())
        if c0 == m:
            continue
        d = np.exp2(-reg).sum() + m * float(he.phi(mp.mpf(c0) / m))
        cap = np.minimum(reg, q + 1)
        cq1 = int((cap == q + 1).sum())
        dq = (m * float(he.sigma(mp.mpf(c0) / m)) + np.exp2(-cap[(cap >= 1) & (cap <= q)]).sum()
              + m * tau(1 - cq1 / m) * 2.0 ** -q)
        worst = max(worst, abs(dq - d) / (cq1 * 2.0 ** -(q + 1)) if cq1 else abs(dq - d) * 1e9)
    check("|D_q - D| <= C_{q+1} 2^-(q+1)", worst <= 1 + 1e-9, f"max ratio {worst:.4f}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    check_identities()
    check_transfer()
    check_exact()
    check_empty()
    check_regressions()
    check_bennett()
    check_uniform(args.quick)
    check_cor4()
    check_cap()
    print()
    if failures:
        print(f"{len(failures)} check(s) FAILED: " + "; ".join(failures))
        sys.exit(1)
    print("All checks passed.")
