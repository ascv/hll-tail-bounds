"""Monte Carlo comparison of the tail bounds for the raw estimator with reality.

Not part of the proof. It draws registers from the exact model of the paper
(n balls, m bins, geometric ranks) and counts how often the raw estimator
leaves the interval each theorem talks about.

    python3 simulate.py                       # ideal hash model
    python3 simulate.py --hll-path /path/to/HyperLogLog   # also the real C library

A row fails only if the observed frequency is above the bound by more than
four binomial standard errors.
"""

from __future__ import annotations

import argparse
import math
import sys

import numpy as np

from hlltail import (linear_counting_bounds, lower_tail_bound, register,
                     simple_bound, standard_alpha, upper_tail_bound)

failures: list[str] = []


def sample_registers(n: int, m: int, trials: int, rng: np.random.Generator) -> np.ndarray:
    """Exact draw of (M_1..M_m), `trials` times: multinomial counts, then the
    maximum of N geometric ranks by inverting P(M <= k | N) = (1 - 2^-k)^N."""
    counts = rng.multinomial(n, np.full(m, 1.0 / m), size=trials)
    u = rng.random((trials, m))
    with np.errstate(divide="ignore", invalid="ignore"):
        tail = -np.expm1(np.log(u) / counts)          # 1 - u^(1/N)
        reg = np.ceil(-np.log2(tail))
    reg[counts == 0] = 0
    return np.maximum(reg, np.minimum(counts, 1))     # guards rounding at k = 1


def sample_z_and_empty(n: int, m: int, trials: int, rng) -> tuple[np.ndarray, np.ndarray]:
    zs, empties = [], []
    chunk = max(1, min(trials, 4_000_000 // m))
    done = 0
    while done < trials:
        t = min(chunk, trials - done)
        reg = sample_registers(n, m, t, rng)
        zs.append(np.exp2(-reg).sum(axis=1))
        empties.append((reg == 0).sum(axis=1))
        done += t
    return np.concatenate(zs), np.concatenate(empties)


def library_z(n: int, p: int, trials: int, hll_path: str) -> np.ndarray:
    """Z from the real C extension (Murmur64A hash), one seed per trial."""
    sys.path.insert(0, hll_path)
    from HLL import HyperLogLog

    out = np.empty(trials)
    for t in range(trials):
        h = HyperLogLog(p=p, seed=t + 1, sparse=False)
        h.add_range(0, n)
        out[t] = np.exp2(-np.frombuffer(h.registers(), dtype=np.uint8).astype(float)).sum()
    return out


def report(name: str, observed: float, bound: float, trials: int) -> str:
    slack = 4 * math.sqrt(max(bound, 1e-12) * (1 - min(bound, 1)) / trials)
    ok = observed <= bound + slack
    if not ok:
        failures.append(name)
    return f"{observed:9.2e} <= {bound:9.2e}{'' if ok else '  FAIL'}"


def theorem2(z: np.ndarray, n: int, m: int, label: str) -> None:
    r = register(n, m)
    trials = len(z)
    alpha = standard_alpha(m)
    est = alpha * m * m / z
    centre = float(r.centre(alpha))
    beta = math.sqrt(float(r.beta2))
    lam_z = float(r.lam) * z
    print(f"\n{label}: m = {m}, n = {n} (n/m = {n / m:g}), {trials} trials")
    print(f"  mu = {float(r.mu):.6f}  beta^2 = {float(r.beta2):.5f}  kappa = {float(r.kappa):.4f}"
          f"  n~/n = {centre / n:.6f}")
    print(f"  E[lam Z]/m: simulated {lam_z.mean() / m:.6f}, exact {float(r.mu):.6f};"
          f"  Var(lam Z)/m: simulated {lam_z.var() / m:.5f} <= sigma^2 = {float(r.sigma2):.5f}")
    print("    eps        P(E >= (1+eps) n~)  bound        P(E <= (1-eps) n~)  bound")
    for zscore in (1, 2, 3, 4, 6):
        eps = zscore * beta / math.sqrt(m)
        up = report(f"{label} upper z={zscore}", float((est >= (1 + eps) * centre).mean()),
                    upper_tail_bound(eps, m, r.beta2), trials)
        if eps < 1:
            lo = report(f"{label} lower z={zscore}", float((est <= (1 - eps) * centre).mean()),
                        lower_tail_bound(eps, m, r.beta2, r.kappa), trials)
        else:
            lo = "(eps >= 1: impossible)"
        print(f"    {eps:7.4f}    {up}      {lo}")
    if m >= 64 and n >= 5 * m:
        print("    eps        P(|E - n| >= eps n)   Corollary 2")
        for eps in (0.05, 0.1, 0.2, 0.3, 0.5):
            row = report(f"{label} corollary eps={eps}", float((np.abs(est - n) >= eps * n).mean()),
                         simple_bound(eps, m), trials)
            print(f"    {eps:7.4f}    {row}")


def theorem3(empty: np.ndarray, n: int, m: int) -> None:
    trials = len(empty)
    with np.errstate(divide="ignore"):
        est = m * np.log(m / empty)                   # +inf when no register is empty
    print(f"\nlinear counting: m = {m}, n = {n} (n/m = {n / m:g}), {trials} trials")
    print("    eps        P(L >= (1+eps) n)   bound        P(L <= (1-eps) n)   bound")
    for eps in (0.02, 0.05, 0.1, 0.2):
        b_up, b_lo = linear_counting_bounds(eps, n, m)
        up = report(f"LC upper {n},{m},{eps}", float((est >= (1 + eps) * n).mean()), b_up, trials)
        lo = report(f"LC lower {n},{m},{eps}", float((est <= (1 - eps) * n).mean()), b_lo, trials)
        print(f"    {eps:7.4f}    {up}      {lo}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=200_000)
    ap.add_argument("--seed", type=int, default=20261229)
    ap.add_argument("--hll-path", help="directory holding the built HLL extension")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)

    print("=== Theorem 2 and Corollary 2: raw estimator, ideal hash model ===")
    for m, lam in ((16, 5), (64, 5), (64, 100), (256, 0.5), (256, 2), (1024, 5), (1024, 1000), (4096, 20)):
        n = int(lam * m)
        z, _ = sample_z_and_empty(n, m, args.trials if m <= 1024 else args.trials // 4, rng)
        theorem2(z, n, m, "ideal")

    print("\n=== Theorem 3: linear counting, ideal hash model ===")
    for m, lam in ((1024, 0.1), (1024, 1), (1024, 2.5)):
        n = int(lam * m)
        _, empty = sample_z_and_empty(n, m, args.trials, rng)
        theorem3(empty, n, m)

    if args.hll_path:
        print("\n=== Theorem 2 with the real library (Murmur64A, not an ideal hash) ===")
        for p, lam in ((6, 20), (10, 5)):
            m = 2**p
            n = lam * m
            theorem2(library_z(n, p, min(args.trials, 50_000), args.hll_path), n, m, "library")

    print()
    if failures:
        print("FAILED:", "; ".join(failures))
        sys.exit(1)
    print("No observed frequency exceeds its bound.")


if __name__ == "__main__":
    main()
