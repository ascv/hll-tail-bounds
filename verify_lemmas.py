"""Numerical check of every inequality used for the raw estimator.

This is not part of the proof. It evaluates both sides of each lemma with
50-digit arithmetic on a grid of (n, m) and reports the worst case, so an
algebra slip in the proof would show up as a violation.

    python3 verify_lemmas.py
"""

from __future__ import annotations

import itertools
import math
import sys

import mpmath as mp

from hlltail import ALPHA_INF, cdf, pmf, raw_moment, register, standard_alpha

mp.mp.dps = 50
LN2 = mp.log(2)
TOL = mp.mpf(10) ** -40   # rounding allowance at 50 digits
failures: list[str] = []


def check(name: str, ok: bool, detail: str) -> None:
    print(f"  [{'ok' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        failures.append(name)


GRID = [(n, m) for m in (1, 2, 16, 64, 1024, 16384)
        for n in sorted({1, 2, 5, m // 2 or 1, m, 2 * m, 5 * m, 13 * m, 100 * m, 12345 * m})]


def lemma2_moments() -> None:
    print("Lemma 2: E[X^j] from the cdf equals the direct sum over the pmf")
    worst = 0
    for n, m in GRID:
        p = pmf(n, m)
        for j in (1, 2, 3):
            direct = mp.fsum(pk * mp.mpf(2) ** (-j * k) for k, pk in enumerate(p))
            worst = max(worst, abs(direct - raw_moment(j, n, m)))
    check("moment formula", worst < mp.mpf(10) ** -40, f"max abs difference {mp.nstr(worst, 3)}")


def lemma3_domination() -> None:
    print("Lemma 3: P(Y >= u) <= exp(-u)")
    worst = mp.mpf("-inf")
    for n, m in GRID:
        lam = mp.mpf(n) / m
        # P(Y >= u) only changes at u = lam * 2^-k, where it equals P(M <= k).
        for k in range(0, 200):
            u = lam * mp.mpf(2) ** -k
            worst = max(worst, mp.log(cdf(k, n, m)) + u)   # must be <= 0
    check("exponential domination", worst <= TOL, f"max of log P(Y>=u) + u = {mp.nstr(worst, 3)}")


def lemma4_central_moments_and_mgf() -> None:
    print("Lemma 4: central moments and the two moment generating functions")
    worst_mom = mp.mpf("-inf")
    worst_right = mp.mpf("-inf")
    worst_left = mp.mpf("-inf")
    for n, m in GRID:
        r = register(n, m)
        p = pmf(n, m)
        ys = [r.lam * mp.mpf(2) ** -k for k in range(len(p))]
        for k in range(3, 16):
            central = mp.fsum(pk * (y - r.mu) ** k for pk, y in zip(p, ys))
            bound = mp.exp(-r.mu) * mp.factorial(k)
            if k % 2 == 0:
                bound += r.mu ** (k - 2) * r.sigma2
            worst_mom = max(worst_mom, central / bound)
        for frac in (0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999):
            s = frac / r.c
            log_mgf = mp.log(mp.fsum(pk * mp.exp(s * (y - r.mu)) for pk, y in zip(p, ys)))
            worst_right = max(worst_right, log_mgf / (r.sigma2 * s**2 / (2 * (1 - r.c * s))))
        for s in (0.01, 0.1, 0.5, 1, 2, 5, 20, 100):
            log_mgf = mp.log(mp.fsum(pk * mp.exp(-s * (y - r.mu)) for pk, y in zip(p, ys)))
            bennett = r.sigma2 * (mp.exp(s * r.mu) - 1 - s * r.mu) / r.mu**2
            worst_left = max(worst_left, log_mgf / bennett)
    check("central moments (k = 3..15)", worst_mom <= 1, f"max ratio to the bound {mp.nstr(worst_mom, 5)}")
    check("right MGF (sub-gamma)", worst_right <= 1, f"max ratio to the bound {mp.nstr(worst_right, 5)}")
    check("left MGF (Bennett)", worst_left <= 1 + TOL, f"max ratio to the bound {mp.nstr(worst_left, 5)}")


def lemma1_negative_association() -> None:
    """Exact check of E[prod f(M_j)] <= prod E[f(M_j)] for m = 2 and m = 3,
    by conditioning on the multinomial counts: given the counts, registers
    are independent with P(M <= k | N) = (1 - 2^-k)^N."""
    print("Lemma 1: product inequality for the registers (exact, m = 2 and 3)")
    kmax = 80

    def cond_pmf(count: int) -> list:
        c = [(1 - mp.mpf(2) ** -k) ** count if count else mp.mpf(1) for k in range(kmax + 1)]
        return [c[0]] + [c[k] - c[k - 1] for k in range(1, kmax + 1)]

    worst = mp.mpf("-inf")
    for m, n in ((2, 1), (2, 2), (2, 7), (2, 30), (3, 2), (3, 5), (3, 12)):
        lam = mp.mpf(n) / m
        cond = [cond_pmf(c) for c in range(n + 1)]
        for s in (-5, -1, -0.2, 0.2, 0.9, 3):
            f = [mp.exp(s * lam * mp.mpf(2) ** -k) for k in range(kmax + 1)]
            ef_given = [mp.fsum(pk * fk for pk, fk in zip(cond[c], f)) for c in range(n + 1)]
            joint = mp.mpf(0)
            single = mp.mpf(0)
            for counts in itertools.product(range(n + 1), repeat=m - 1):
                last = n - sum(counts)
                if last < 0:
                    continue
                counts = (*counts, last)
                prob = mp.factorial(n) / mp.fprod(mp.factorial(c) for c in counts) / mp.mpf(m) ** n
                joint += prob * mp.fprod(ef_given[c] for c in counts)
                single += prob * ef_given[counts[0]]
            worst = max(worst, joint / single**m)
    check("E[prod] <= prod E", worst <= 1 + mp.mpf(10) ** -40, f"max ratio {mp.nstr(worst, 12)}")


def lemma5_dyadic_sums() -> None:
    print("Lemma 5: sum over all integers k of (lam 2^-k)^j exp(-lam 2^-k)")
    tau = 2 * mp.pi / LN2
    claimed = {1: mp.mpf("9.9e-6"), 2: mp.mpf("9.02e-5"), 3: mp.mpf("4.19e-4"), 4: mp.mpf("1.34e-3")}
    for j in (1, 2, 3, 4):
        fourier = 2 * mp.fsum(abs(mp.gamma(j + 1j * tau * ell)) for ell in range(1, 6)) / mp.gamma(j)
        observed = mp.mpf(0)
        for i in range(400):          # one period of log2(lam)
            lam = mp.mpf(2) ** (mp.mpf(i) / 400)
            total = mp.fsum((lam * mp.mpf(2) ** -k) ** j * mp.exp(-lam * mp.mpf(2) ** -k)
                            for k in range(-12, 260))
            observed = max(observed, abs(total * LN2 / mp.gamma(j) - 1))
        ok = observed <= fourier <= claimed[j]
        check(f"theta_{j}", ok, f"observed {mp.nstr(observed, 4)} <= Fourier bound "
                                f"{mp.nstr(fourier, 4)} <= claimed {mp.nstr(claimed[j], 4)}")
    closed = mp.sqrt(mp.pi * tau / mp.sinh(mp.pi * tau))
    check("|Gamma(1 + i tau)|", abs(closed - abs(mp.gamma(1 + 1j * tau))) < mp.mpf(10) ** -30,
          f"sqrt(pi tau / sinh(pi tau)) = {mp.nstr(closed, 6)}")


def lemma6_regime_constants() -> None:
    print("Lemma 6 and Corollaries 1, 2: constants for m >= 64, n >= 5m")
    gamma = mp.mpf(8) / 15
    worst = dict(mu_lo=mp.inf, mu_hi=-mp.inf, s_lo=mp.inf, s_hi=-mp.inf)
    max_beta2 = max_kappa = mp.mpf(0)
    rho_lo, rho_hi = mp.inf, -mp.inf
    for p_ in range(4, 19, 2):
        m = 2**p_
        for lam in (5, 6, 7, 9, 10, 13, 17, 20, 33, 64, 100, 1000, 10**5):
            n = lam * m
            r = register(n, m)
            mu_lo = mp.mpf("0.721113") - gamma * mp.mpf("1.4435") / n
            mu_hi = mp.mpf("0.721355")
            ey2_lo = mp.mpf("1.078517") - gamma * mp.mpf("6.501") / n
            ey2_hi = mp.mpf("1.082119")
            worst["mu_lo"] = min(worst["mu_lo"], r.mu - mu_lo)
            worst["mu_hi"] = max(worst["mu_hi"], r.mu - mu_hi)
            worst["s_lo"] = min(worst["s_lo"], r.sigma2 - (ey2_lo - mu_hi**2))
            worst["s_hi"] = max(worst["s_hi"], r.sigma2 - (ey2_hi - mu_lo**2))
            if m >= 64:
                max_beta2 = max(max_beta2, r.beta2)
                max_kappa = max(max_kappa, r.kappa)
                rho = standard_alpha(m) / r.mu
                rho_lo, rho_hi = min(rho_lo, rho + mp.mpf("1.08") / m), max(rho_hi, rho)
    check("mu lower bound", worst["mu_lo"] >= 0, f"min slack {mp.nstr(worst['mu_lo'], 3)}")
    check("mu upper bound", worst["mu_hi"] <= 0, f"max excess {mp.nstr(worst['mu_hi'], 3)}")
    check("sigma^2 lower bound", worst["s_lo"] >= 0, f"min slack {mp.nstr(worst['s_lo'], 3)}")
    check("sigma^2 upper bound", worst["s_hi"] <= 0, f"max excess {mp.nstr(worst['s_hi'], 3)}")
    check("beta^2 <= 1.095", max_beta2 <= mp.mpf("1.095"), f"max beta^2 on the grid {mp.nstr(max_beta2, 6)}")
    check("kappa <= 2.605", max_kappa <= mp.mpf("2.605"), f"max kappa on the grid {mp.nstr(max_kappa, 6)}")
    check("bias: n~/n >= 1 - 1.08/m - 3e-4", rho_lo >= 1 - mp.mpf("3e-4"),
          f"min of n~/n + 1.08/m = {mp.nstr(rho_lo, 8)}")
    check("bias: n~/n <= 1 + 2.6e-4", rho_hi <= 1 + mp.mpf("2.6e-4"), f"max n~/n = {mp.nstr(rho_hi, 8)}")

    print("  the arithmetic of Lemma 6 and Corollary 1 (m >= 64, n >= 320), redone:")
    n0 = 320
    mu_lo = mp.mpf("0.721113") - gamma * mp.mpf("1.4435") / n0
    mu_hi = mp.mpf("0.721355")
    s_lo = mp.mpf("1.078517") - gamma * mp.mpf("6.501") / n0 - mu_hi**2
    s_hi = mp.mpf("1.082119") - mu_lo**2
    beta2 = s_hi / mu_lo**2
    c = 2 * mp.exp(-mu_lo) / s_lo + mp.mpf(1) / 11
    kappa = c / mu_lo
    print(f"    mu in [{mp.nstr(mu_lo, 6)}, {mp.nstr(mu_hi, 6)}], sigma^2 in "
          f"[{mp.nstr(s_lo, 6)}, {mp.nstr(s_hi, 6)}]")
    check("derived beta^2", beta2 <= mp.mpf("1.095"), f"{mp.nstr(beta2, 6)} <= 1.095")
    check("derived kappa", kappa <= mp.mpf("2.605") and c >= 1, f"c = {mp.nstr(c, 6)}, kappa = {mp.nstr(kappa, 6)} <= 2.605")
    # Corollary 2's polynomial comparisons, on a fine grid of eps.
    ok = True
    for i in range(1, 1000):
        e = mp.mpf(i) / 1000
        up = 2 * (1 + e) * (mp.mpf("1.095") * (1 + e) + e / 3) * (1 + mp.mpf("2.6e-4")) ** 2
        lo = 2 * (1 - e) * (mp.mpf("1.095") * (1 - e) + mp.mpf("2.605") * e)
        ok &= up <= mp.mpf("2.2") * (1 + mp.mpf("1.2") * e) ** 2 and lo <= mp.mpf("2.2") * (1 + mp.mpf("1.2") * e) ** 2
    check("denominators <= 2.2 (1 + 1.2 eps)^2", bool(ok), "for eps in (0, 1)")
    print(f"    asymptotic values: alpha_inf = {ALPHA_INF:.6f}, "
          f"beta^2 = {3 * math.log(2) - 1:.6f}, beta = {math.sqrt(3 * math.log(2) - 1):.6f}")


if __name__ == "__main__":
    lemma1_negative_association()
    lemma2_moments()
    lemma3_domination()
    lemma4_central_moments_and_mgf()
    lemma5_dyadic_sums()
    lemma6_regime_constants()
    print()
    if failures:
        print("FAILED:", ", ".join(failures))
        sys.exit(1)
    print("All checks passed.")
