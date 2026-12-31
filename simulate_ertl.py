"""Monte Carlo comparison of the bounds for Ertl's estimator with reality.

Not part of the proof. Draws sketches from the exact model (n items, m
registers, geometric ranks), computes Ertl's estimate, and counts how often
it leaves the intervals of Theorems 4 and 5 and Corollary 5.

    python3 simulate_ertl.py
    python3 simulate_ertl.py --hll-path /path/to/HyperLogLog   # also the real C library

A row fails only if the observed frequency is above the bound by more than
four binomial standard errors.
"""

from __future__ import annotations

import argparse
import math
import sys

import mpmath as mp
import numpy as np

import hllertl as he
from simulate import sample_registers

failures: list[str] = []


def sample_estimates(n: int, m: int, trials: int, rng) -> np.ndarray:
    out, done = [], 0
    chunk = max(1, min(trials, 4_000_000 // m))
    while done < trials:
        t = min(chunk, trials - done)
        reg = sample_registers(n, m, t, rng)
        out.append(he.estimator(np.exp2(-reg).sum(axis=1), (reg == 0).sum(axis=1), m))
        done += t
    return np.concatenate(out)


def library_estimates(n: int, p: int, trials: int, hll_path: str) -> np.ndarray:
    """Ertl's estimate from the real C extension (Murmur64A), one seed per
    trial. Also checks that our formula reproduces the library's own answer."""
    sys.path.insert(0, hll_path)
    from HLL import HyperLogLog

    m = 2**p
    out = np.empty(trials)
    worst = 0.0
    for t in range(trials):
        h = HyperLogLog(p=p, seed=t + 1, sparse=False)
        h.add_range(0, n)
        reg = np.frombuffer(h.registers(), dtype=np.uint8).astype(float)
        out[t] = he.estimator(np.exp2(-reg).sum(), (reg == 0).sum(), m)
        worst = max(worst, abs(out[t] - h.cardinality()))
    print(f"  largest |our formula - library.cardinality()| = {worst:.3f} (the library rounds to an integer)")
    if worst > 0.5 + 1e-6 * n:
        failures.append(f"library estimate differs, n={n}, p={p}")
    return out


def report(name: str, observed: float, bound: float, trials: int) -> str:
    slack = 4 * math.sqrt(max(bound, 1e-12) * (1 - min(bound, 1)) / trials)
    ok = observed <= bound + slack
    if not ok:
        failures.append(name)
    return f"{observed:9.2e} <= {bound:9.2e}{'' if ok else '  FAIL'}"


def corollary5(eps: float, n: int, m: int) -> float:
    b = 2.5e-4
    if n < 8 * m or eps <= b:
        return 1.0
    return he._exp_up(min(0.0, math.log(5) - m * (eps - b) ** 2 / (2.2 * (1 + 1.45 * eps) ** 2)))


def corollary3a(eps: float, n: int, m: int) -> float:
    """Uniform overestimation bound, any n and m (relative to n-tilde)."""
    return he._exp_up(min(0.0, 1 + 0.5 * math.log(n)
                          - m * eps**2 / (2 * (1 + eps) * (1.08 * (1 + eps) + 0.667 * eps))))


def run(est: np.ndarray, n: int, m: int, label: str) -> None:
    c = he.constants(mp.mpf(n) / m)
    trials = len(est)
    centre = n * float(c.centre_ratio)
    bf, be = float(c.beta2(1)), float(c.beta2(0))
    print(f"\n{label}: m = {m}, n = {n} (n/m = {n / m:g}), {trials} trials")
    print(f"  mean / n = {est.mean() / n:.5f}   m Var / n^2 = {m * est.var() / n**2:.4f}"
          f"   beta_f^2 = {bf:.4f}   beta_E^2 = {be:.4f}   kappa_f = {float(c.kappa(1)):.4f}")
    print("    eps        P(E >= (1+eps) n~)  Thm 4        Cor 3(a)     P(E <= (1-eps) n~)  Thm 5")
    for zscore in (2, 3, 4, 6):
        eps = zscore * math.sqrt(bf / m)
        obs_up = float((est >= (1 + eps) * centre).mean())
        up = report(f"{label} over n={n} m={m} z={zscore}", obs_up, he.over_bound_best(eps, n, m), trials)
        up3 = report(f"{label} cor3a n={n} m={m} z={zscore}", obs_up, corollary3a(eps, n, m), trials)
        if eps < 1:
            lo = report(f"{label} under n={n} m={m} z={zscore}", float((est <= (1 - eps) * centre).mean()),
                        he.under_bound_best(eps, n, m), trials)
        else:
            lo = "(eps >= 1: impossible)"
        print(f"    {eps:7.4f}    {up}   {up3.split('<= ')[1]:>10}     {lo}")
    if n >= 8 * m:
        print("    eps        P(|E - n| >= eps n)   Corollary 5")
        for eps in (0.05, 0.1, 0.2, 0.3, 0.5):
            row = report(f"{label} cor5 n={n} m={m} eps={eps}", float((np.abs(est - n) >= eps * n).mean()),
                         corollary5(eps, n, m), trials)
            print(f"    {eps:7.4f}    {row}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=200_000)
    ap.add_argument("--seed", type=int, default=20261229)
    ap.add_argument("--hll-path", help="directory holding the built HLL extension")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)

    print("=== Ertl's estimator, ideal hash model ===")
    grid = [(16, 5), (64, 0.05), (64, 1), (64, 100), (1024, 0.01), (1024, 0.1), (1024, 0.5),
            (1024, 1), (1024, 3), (1024, 8), (1024, 1000), (4096, 2), (4096, 20)]
    for m, lam in grid:
        n = max(1, int(lam * m))
        trials = args.trials if m <= 1024 else args.trials // 4
        run(sample_estimates(n, m, trials, rng), n, m, "ideal")

    if args.hll_path:
        print("\n=== The real library (Murmur64A, not an ideal hash; dense mode) ===")
        for p, lam in ((6, 20), (10, 0.5), (10, 5)):
            m = 2**p
            n = int(lam * m)
            run(library_estimates(n, p, min(args.trials, 50_000), args.hll_path), n, m, "library")

    print()
    if failures:
        print("FAILED:", "; ".join(failures))
        sys.exit(1)
    print("No observed frequency exceeds its bound.")


if __name__ == "__main__":
    main()
