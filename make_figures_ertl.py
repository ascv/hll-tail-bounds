"""Figures for Ertl's estimator. Writes into figures/.

    python3 make_figures_ertl.py            # reuse cached simulations in results/
    python3 make_figures_ertl.py --resimulate

fig6: the variance constants beta_f^2 and beta_E^2 against the load, with
      the simulated variance of the estimator.
fig7: simulated tail probabilities against Theorems 4 and 5 and Corollary 5.
"""

from __future__ import annotations

import argparse
import csv
import math
import os
from concurrent.futures import ProcessPoolExecutor

import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

import hllertl as he
from make_figures import (AQUA, BETA2_INF, BLUE, INK, MUTED, ORANGE, RES, save)
from simulate import sample_registers

EPS_GRID = np.round(np.arange(0.005, 0.6001, 0.005), 3)


def _estimates(n: int, m: int, trials: int, seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    reg = sample_registers(n, m, trials, rng)
    return he.estimator(np.exp2(-reg).sum(axis=1), (reg == 0).sum(axis=1), m)


def _variance_job(args):
    n, m, trials, seed = args
    est = _estimates(n, m, trials, seed) / n
    return est.sum(), (est**2).sum(), trials


def _tail_job(args):
    n, m, trials, seed, centre = args
    ratio = np.sort(_estimates(n, m, trials, seed) / centre)
    over = trials - np.searchsorted(ratio, 1 + EPS_GRID, side="left")
    under = np.searchsorted(ratio, 1 - EPS_GRID, side="right")
    return over, under


def _pool():
    return ProcessPoolExecutor(max_workers=min(16, os.cpu_count() or 1))


def simulated_variance(m: int, loads, trials: int, resimulate: bool):
    path = RES / f"ertl_variance_m{m}.csv"
    if path.exists() and not resimulate:
        rows = list(csv.DictReader(path.open()))
        return (np.array([int(r["n"]) for r in rows]), np.array([float(r["m_var_over_n2"]) for r in rows]),
                int(rows[0]["trials"]))
    ns, out = [], []
    chunk = max(1, 2_000_000 // m)
    reps = math.ceil(trials / chunk)
    with _pool() as pool:
        for i, lam in enumerate(loads):
            n = max(2, int(round(lam * m)))
            s1 = s2 = cnt = 0.0
            for a, b, c in pool.map(_variance_job, [(n, m, chunk, 77_000 + 1000 * i + r) for r in range(reps)]):
                s1, s2, cnt = s1 + a, s2 + b, cnt + c
            ns.append(n)
            out.append(m * (s2 / cnt - (s1 / cnt) ** 2))
    with path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["n", "m_var_over_n2", "trials"])
        for n, v in zip(ns, out):
            w.writerow([n, v, chunk * reps])
    return np.array(ns), np.array(out), chunk * reps


def simulated_tails(n: int, m: int, trials: int, resimulate: bool):
    path = RES / f"ertl_tail_counts_m{m}_n{n}.csv"
    if path.exists() and not resimulate:
        rows = list(csv.DictReader(path.open()))
        return (np.array([int(r["count_over"]) for r in rows]), np.array([int(r["count_under"]) for r in rows]),
                int(rows[0]["trials"]))
    centre = n * float(he.constants(n / m).centre_ratio)
    chunk = max(1, 2_000_000 // m)
    reps = math.ceil(trials / chunk)
    over = np.zeros(len(EPS_GRID), dtype=np.int64)
    under = np.zeros(len(EPS_GRID), dtype=np.int64)
    with _pool() as pool:
        for o, u in pool.map(_tail_job, [(n, m, chunk, 91_000 + r, centre) for r in range(reps)]):
            over += o
            under += u
    with path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["eps", "count_over", "count_under", "trials"])
        for e, o, u in zip(EPS_GRID, over, under):
            w.writerow([e, o, u, chunk * reps])
    return over, under, chunk * reps


def fig_variance(resimulate: bool) -> None:
    m = 1024
    lams = np.logspace(-2, 3, 240)
    cs = [he.constants(l) for l in lams]
    bf = np.array([float(c.beta2(1)) for c in cs])
    be = np.array([float(c.beta2(0)) for c in cs])
    sim_loads = [0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 3, 5, 8, 16, 50, 200, 1000]
    ns, var, trials = simulated_variance(m, sim_loads, 200_000, resimulate)
    fig, ax = plt.subplots(figsize=(5.4, 3.3))
    ax.axhline(BETA2_INF, color=MUTED, ls=(0, (1, 1.5)), lw=1.2)
    ax.axhline(0.5, color=MUTED, ls=(0, (1, 1.5)), lw=1.2)
    ax.plot(lams, be, color=ORANGE, label="$\\beta_E^2$: no adjustment")
    ax.plot(lams, bf, color=BLUE, label="$\\beta_f^2$: with the regression adjustment")
    ax.plot(ns / m, var, ls="none", marker="o", ms=4.2, mfc=INK, mec="white", mew=0.5,
            label=f"simulated $m\\,\\mathrm{{Var}}(\\hat E)/n^2$, $m = {m}$")
    ax.set_xscale("log")
    ax.set_xlim(0.01, 1000)
    ax.set_ylim(0, 2.6)
    ax.set_xlabel("load  $n/m$")
    ax.set_ylabel("variance constant")
    ax.annotate("$3\\ln 2 - 1$", xy=(0.0115, BETA2_INF), xytext=(0, 3), textcoords="offset points",
                color=MUTED, fontsize=8)
    ax.annotate("$1/2$", xy=(300, 0.5), xytext=(0, 3), textcoords="offset points", color=MUTED, fontsize=8)
    ax.legend(loc="upper right")
    fig.tight_layout()
    save(fig, "fig6_ertl_variance_constant")


def fig_tails(resimulate: bool) -> None:
    m = 1024
    cases = [(512, 4_000_000, 0.22), (8192, 4_000_000, 0.26)]
    fig, axes = plt.subplots(2, 2, figsize=(7.0, 5.6), sharey="row")
    for row, (n, trials, xmax) in enumerate(cases):
        over, under, total = simulated_tails(n, m, trials, resimulate)
        c = he.constants(n / m)
        bf = float(c.beta2(1))
        eps = np.linspace(0.01, xmax, 36)
        b_over = np.array([he.over_bound_best(e, n, m) for e in eps])
        b_under = np.array([he.under_bound_best(e, n, m) for e in eps])
        fine = np.linspace(0.002, xmax, 300)
        gauss = norm.sf(fine * math.sqrt(m / bf))
        cor5 = np.minimum(1, 5 * np.exp(-m * np.maximum(fine - 2e-5 - 2.5e-4, 0) ** 2 / (2.2 * (1 + 1.45 * fine) ** 2)))   # eps about n* is at least eps - 2e-5 about n
        floor = 10 / total
        for col, (counts, bound, name) in enumerate(((over, b_over, "Theorem 4"), (under, b_under, "Theorem 5"))):
            ax = axes[row, col]
            keep = (counts >= 10) & (EPS_GRID <= xmax)
            if n >= 8 * m:
                ax.plot(fine, cor5, color=AQUA, label="Corollary 5 (two-sided, $n \\geq 8m$)")
            ax.plot(eps, bound, color=BLUE, label="Theorems 4 and 5")
            ax.plot(fine, gauss, color=MUTED, ls=(0, (1, 1.5)), lw=1.4,
                    label="normal approximation with $\\beta_f^2$ (not a bound)")
            ax.plot(EPS_GRID[keep], counts[keep] / total, ls="none", marker="o", ms=3.2,
                    mfc=INK, mec="white", mew=0.4, label="simulation")
            ax.set_yscale("log")
            ax.set_ylim(floor / 3, 1.5)
            ax.set_xlim(0, xmax)
            sign = "\\geq (1+\\varepsilon)" if col == 0 else "\\leq (1-\\varepsilon)"
            ax.set_title(f"$n/m = {n / m:g}$:  $\\mathbb{{P}}(\\hat E {sign}\\,n^\\ast)$   [{name}]", loc="left")
            if col == 1:
                ax.annotate(f"{total / 1e6:.0f} million simulated sketches\n$m = {m}$, $n = {n}$",
                            xy=(0.97, 0.95), xycoords="axes fraction", ha="right", va="top", fontsize=8, color=INK)
            if row == 1:
                ax.set_xlabel("relative deviation $\\varepsilon$")
            if col == 0:
                ax.set_ylabel("probability")
    handles, labels = axes[1, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=2, bbox_to_anchor=(0.5, -0.07), columnspacing=1.4)
    fig.tight_layout()
    save(fig, "fig7_ertl_tail_probabilities")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--resimulate", action="store_true")
    ap.add_argument("--only", nargs="*", choices=["variance", "tails"])
    args = ap.parse_args()
    todo = args.only or ["variance", "tails"]
    if "variance" in todo:
        fig_variance(args.resimulate)
    if "tails" in todo:
        fig_tails(args.resimulate)
