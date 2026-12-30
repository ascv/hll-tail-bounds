"""Figures for the paper. Writes PDF and PNG into figures/.

    python3 make_figures.py            # reuse cached simulations in results/
    python3 make_figures.py --resimulate

Simulated tail frequencies are cached as CSV in results/ because they take
a few minutes; everything else is computed from the formulas in hlltail.py.
"""

from __future__ import annotations

import argparse
import csv
import math
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

from hlltail import (lower_tail_bound, register, simple_bound, standard_alpha,
                     upper_tail_bound)
from simulate import sample_registers

HERE = Path(__file__).parent
FIG = HERE / "figures"
RES = HERE / "results"

# Palette (dataviz reference palette, light surface; validated order).
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
INK, MUTED, GRID = "#191919", "#666666", "#e6e6e6"
BETA2_INF = 3 * math.log(2) - 1
KAPPA_INF = (2 * math.exp(-1 / (2 * math.log(2))) / (BETA2_INF / (4 * math.log(2) ** 2)) + 1 / 11) * 2 * math.log(2)

plt.rcParams.update({
    "font.size": 9, "axes.titlesize": 9.5, "axes.labelsize": 9, "legend.fontsize": 8,
    "xtick.labelsize": 8, "ytick.labelsize": 8,
    "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": MUTED,
    "xtick.color": MUTED, "ytick.color": MUTED, "xtick.labelcolor": INK, "ytick.labelcolor": INK,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6, "axes.axisbelow": True,
    "lines.linewidth": 1.8, "legend.frameon": False, "mathtext.fontset": "cm",
    "figure.dpi": 110, "savefig.dpi": 300, "savefig.bbox": "tight", "pdf.fonttype": 42,
})


def save(fig, name: str) -> None:
    FIG.mkdir(exist_ok=True)
    fig.savefig(FIG / f"{name}.pdf")
    fig.savefig(FIG / f"{name}.png")
    plt.close(fig)
    print("wrote", FIG / f"{name}.pdf")


# ------------------------------------------------------------- simulation

EPS_GRID = np.round(np.arange(0.005, 1.2001, 0.005), 3)


def _tail_counts(args) -> tuple[np.ndarray, np.ndarray]:
    n, m, trials, seed = args
    rng = np.random.default_rng(seed)
    ratio = standard_alpha(m) * m * m / np.exp2(-sample_registers(n, m, trials, rng)).sum(axis=1) / n
    ratio.sort()
    over = trials - np.searchsorted(ratio, 1 + EPS_GRID, side="left")    # E >= (1+eps) n
    under = np.searchsorted(ratio, 1 - EPS_GRID, side="right")           # E <= (1-eps) n
    return over, under


def simulate_tails(n: int, m: int, trials: int, resimulate: bool) -> dict:
    path = RES / f"tail_counts_m{m}_n{n}.csv"
    if path.exists() and not resimulate:
        rows = list(csv.DictReader(path.open()))
        return {"eps": np.array([float(r["eps"]) for r in rows]),
                "over": np.array([int(r["count_over"]) for r in rows]),
                "under": np.array([int(r["count_under"]) for r in rows]),
                "trials": int(rows[0]["trials"])}
    chunk = max(1, 2_000_000 // m)
    jobs = [(n, m, chunk, 1000 * m + i) for i in range(math.ceil(trials / chunk))]
    over = np.zeros(len(EPS_GRID), dtype=np.int64)
    under = np.zeros(len(EPS_GRID), dtype=np.int64)
    with ProcessPoolExecutor(max_workers=min(16, os.cpu_count() or 1)) as pool:
        for o, u in pool.map(_tail_counts, jobs):
            over += o
            under += u
    total = chunk * len(jobs)
    RES.mkdir(exist_ok=True)
    with path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["eps", "count_over", "count_under", "trials"])
        for e, o, u in zip(EPS_GRID, over, under):
            w.writerow([e, o, u, total])
    return {"eps": EPS_GRID, "over": over, "under": under, "trials": total}


# ------------------------------------------------------- reference bounds

def gerin_J(x):
    return 1 / x - 1 + np.log(x)


def gerin_over(eps, m, n):
    """Theorem 4 of Gerin (2026), right tail, in terms of E = alpha m^2/Z."""
    y = (1 + eps) / standard_alpha(m)
    c = 2 / y
    delta = c * m * m / n + m * (1 / c - 1) * np.exp(-(n / m) * (1 / c - 1) - 1)
    return np.where(y >= 2, np.exp(-m * gerin_J(y / 2) + delta), np.nan)


def gerin_under(eps, m):
    x = (1 - eps) / standard_alpha(m)
    return np.where(x <= 1, np.exp(-m * gerin_J(np.maximum(x, 1e-12))), np.nan)


def theorem2_curves(eps, n, m):
    """Theorem 2, re-centred from n-tilde to n."""
    r = register(n, m)
    rho = float(r.centre()) / n
    over = np.array([upper_tail_bound((1 + e) / rho - 1, m, r.beta2) if (1 + e) / rho > 1 else 1.0 for e in eps])
    under = np.array([lower_tail_bound(1 - (1 - e) / rho, m, r.beta2, r.kappa)
                      if 0 < 1 - (1 - e) / rho < 1 else (1.0 if (1 - e) / rho >= 1 else 0.0) for e in eps])
    return over, under, r


# ---------------------------------------------------------------- figures

def fig_tails(resimulate: bool) -> None:
    cases = [(128, 10**9, 8_000_000), (1024, 1024 * 1000, 2_000_000)]
    fig, axes = plt.subplots(2, 2, figsize=(7.0, 5.6), sharey="row")
    for row, (m, n, trials) in enumerate(cases):
        sim = simulate_tails(n, m, trials, resimulate)
        xmax = 1.2 if m == 128 else 0.3
        eps = np.linspace(0.002, xmax, 400)
        over, under, r = theorem2_curves(eps, n, m)
        beta = math.sqrt(float(r.beta2))
        cheb = np.minimum(1, float(r.beta2) / (m * eps**2))
        gauss = norm.sf(eps * math.sqrt(m) / beta)
        floor = 10 / sim["trials"]
        for col, (side, bound, ger, counts) in enumerate((
                ("over", over, gerin_over(eps, m, n), sim["over"]),
                ("under", under, gerin_under(eps, m), sim["under"]))):
            ax = axes[row, col]
            keep = (counts >= 10) & (sim["eps"] <= xmax)
            ax.plot(eps, cheb, color=MUTED, ls=(0, (5, 2)), lw=1.2, label="Chebyshev with $\\beta^2$ (heuristic, not a bound)")
            ax.plot(eps, ger, color=ORANGE, label="Gerin (2026), Thm 4")
            ax.plot(eps, bound, color=BLUE, label="Theorem 2 (this paper)")
            ax.plot(eps, gauss, color=MUTED, ls=(0, (1, 1.5)), lw=1.4, label="normal approximation (not a bound)")
            ax.plot(sim["eps"][keep][::2], counts[keep][::2] / sim["trials"], ls="none", marker="o", ms=3.2,
                    mfc=INK, mec="white", mew=0.4, label="simulation")
            ax.set_yscale("log")
            ax.set_ylim(floor / 3, 1.5)
            ax.set_xlim(0, xmax)
            sign = "\\geq (1+\\varepsilon)" if side == "over" else "\\leq (1-\\varepsilon)"
            ax.set_title(f"$m = {m}$:  $\\mathbb{{P}}(E {sign}\\,n)$", loc="left")
            if col == 1:
                n_tex = f"{n:,}".replace(",", "\\,")
                ax.annotate(f"{sim['trials'] / 1e6:.0f} million simulated sketches\n$n = {n_tex}$",
                            xy=(0.97, 0.95 if row == 0 else 0.86), xycoords="axes fraction", ha="right", va="top", fontsize=8, color=INK)
            if row == 1:
                ax.set_xlabel("relative deviation $\\varepsilon$")
            if col == 0:
                ax.set_ylabel("probability")
    handles, labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, bbox_to_anchor=(0.5, -0.06), columnspacing=1.4)
    fig.tight_layout()
    save(fig, "fig1_tail_probabilities")


def fig_rates() -> None:
    eps = np.linspace(0.005, 0.999, 600)
    a = 1 / (2 * math.log(2))
    over = eps**2 / (2 * (1 + eps) * ((1 + eps) * BETA2_INF + eps / 3))
    under = eps**2 / (2 * (1 - eps) * ((1 - eps) * BETA2_INF + KAPPA_INF * eps))
    gauss = eps**2 / (2 * BETA2_INF)
    y = (1 + eps) / a
    g_over = np.where(y >= 2, gerin_J(y / 2), np.nan)
    x = (1 - eps) / a
    g_under = np.where(x <= 1, gerin_J(x), np.nan)
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.0), sharey=True)
    for ax, mine, ger, title in ((axes[0], over, g_over, "overestimation, $E \\geq (1+\\varepsilon)\\,n$"),
                                 (axes[1], under, g_under, "underestimation, $E \\leq (1-\\varepsilon)\\,n$")):
        ax.plot(eps, gauss, color=MUTED, ls=(0, (1, 1.5)), lw=1.4, label="Gaussian rate $\\varepsilon^2/(2\\beta^2)$")
        ax.plot(eps, ger, color=ORANGE, label="Gerin (2026), Thm 4")
        ax.plot(eps, mine, color=BLUE, label="Theorem 2 (this paper)")
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(0.005, 1)
        ax.set_ylim(1e-5, 3)
        ax.set_title(title, loc="left")
        ax.set_xlabel("relative deviation $\\varepsilon$")
    axes[0].set_ylabel("exponent per register,  $-\\ln(\\mathrm{bound})/m$")
    axes[0].legend(loc="upper left")
    fig.tight_layout()
    save(fig, "fig2_rate_functions")


def fig_constants() -> None:
    m = 1024
    lams = np.unique(np.round(np.logspace(-1, 3, 260) * m).astype(int)) / m
    regs = [register(int(round(l * m)), m) for l in lams]
    panels = [
        ("centre of concentration  $\\tilde n/n$", [float(r.centre()) / r.n for r in regs], 1.0, "1", (0.9, 2.0), "log"),
        ("variance constant  $\\beta^2$", [float(r.beta2) for r in regs], BETA2_INF, "$3\\ln 2-1$", (0, 1.25), "linear"),
        ("right-tail scale  $\\kappa$", [float(r.kappa) for r in regs], KAPPA_INF, f"{KAPPA_INF:.3f}", (1, 300), "log"),
    ]
    fig, axes = plt.subplots(1, 3, figsize=(7.0, 2.6))
    for ax, (title, ys, ref, ref_label, ylim, scale) in zip(axes, panels):
        ax.axvspan(5, 1000, color=BLUE, alpha=0.07, lw=0)
        ax.axhline(ref, color=MUTED, ls=(0, (1, 1.5)), lw=1.2)
        ax.plot(lams, ys, color=BLUE)
        ax.set_xscale("log")
        ax.set_yscale(scale)
        ax.set_ylim(*ylim)
        ax.set_xlim(0.1, 1000)
        ax.set_title(title, loc="left")
        ax.set_xlabel("load  $n/m$")
        ax.annotate(ref_label, xy=(0.11, ref), xytext=(2, 3), textcoords="offset points", color=MUTED, fontsize=8)
    axes[0].annotate("$n \\geq 5m$\n(Corollaries 1, 2)", xy=(70, 1.7), ha="center", color=INK, fontsize=8)
    axes[0].set_yticks([1, 1.2, 1.5, 2])
    axes[0].set_yticklabels(["1", "1.2", "1.5", "2"])
    axes[0].minorticks_off()
    fig.tight_layout()
    save(fig, "fig3_constants_vs_load")


def fig_registers_needed() -> None:
    eps = np.logspace(math.log10(0.01), math.log10(0.3), 120)

    def needed(e: float, delta: float) -> float:
        lo, hi = 64.0, 1e12
        for _ in range(80):
            mid = math.sqrt(lo * hi)
            b = 1.08 / mid + 3e-4
            ok = e > b and 2 * math.exp(-mid * (e - b) ** 2 / (2.2 * (1 + 1.2 * e) ** 2)) <= delta
            lo, hi = (lo, mid) if ok else (mid, hi)
        return hi

    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.0), sharey=True)
    for ax, delta in zip(axes, (1e-2, 1e-6)):
        cor2 = np.array([needed(e, delta) for e in eps])
        cheb = BETA2_INF / (delta * eps**2)
        gauss = BETA2_INF * (norm.isf(delta / 2) / eps) ** 2
        ax.plot(eps, cheb, color=MUTED, ls=(0, (5, 2)), lw=1.2, label="Chebyshev, asymptotic variance (heuristic)")
        ax.plot(eps, cor2, color=BLUE, label="Corollary 2 (this paper)")
        ax.plot(eps, gauss, color=MUTED, ls=(0, (1, 1.5)), lw=1.4, label="normal approximation (not a guarantee)")
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(0.01, 0.3)
        ax.set_title(f"failure probability $\\delta = 10^{{{int(round(math.log10(delta)))}}}$", loc="left")
        ax.set_xlabel("relative error $\\varepsilon$")
        ax.set_xticks([0.01, 0.02, 0.05, 0.1, 0.2, 0.3])
        ax.set_xticklabels(["1%", "2%", "5%", "10%", "20%", "30%"])
        ax.minorticks_off()
    axes[0].set_ylabel("registers $m$ needed")
    axes[0].legend(loc="upper right")
    fig.tight_layout()
    save(fig, "fig4_registers_needed")


def fig_negative_association() -> None:
    """Exact Var(Z) / (m Var(X_1)): the effect of the dependence between registers."""
    k = np.arange(0, 90)
    w = np.exp2(-(k + 1.0))                      # 2^-k - 2^-(k+1)
    lams = np.logspace(-1, 3, 200)
    fig, ax = plt.subplots(figsize=(4.6, 3.0))
    for m, color in ((1024, BLUE),):
        ratios = []
        for lam in lams:
            n = max(1, int(round(lam * m)))
            f1 = np.exp(n * np.log1p(-np.exp2(-k) / m))
            ex = (w * f1).sum()
            ex2 = (0.75 * np.exp2(-2.0 * k) * f1).sum()
            f2 = np.exp(n * np.log1p(-(np.exp2(-k)[:, None] + np.exp2(-k)[None, :]) / m))
            cov = (w[:, None] * w[None, :] * f2).sum() - ex * ex
            var = ex2 - ex * ex
            ratios.append((m * var + m * (m - 1) * cov) / (m * var))
        ax.plot(lams, ratios, color=color)
        ax.annotate(f"exact, $m = {m}$", xy=(lams[75], ratios[75]),
                    xytext=(10, -14), textcoords="offset points", color=INK, fontsize=8)
    ax.axhline(1, color=MUTED, ls=(0, (1, 1.5)), lw=1.2)
    ax.annotate("independent registers", xy=(0.11, 1), xytext=(2, 3), textcoords="offset points", color=MUTED, fontsize=8)
    ax.set_xscale("log")
    ax.set_xlim(0.1, 1000)
    ax.set_ylim(0, 1.1)
    ax.set_xlabel("load  $n/m$")
    ax.set_ylabel("$\\mathrm{Var}(Z)\\,/\\,(m\\,\\mathrm{Var}(X_1))$")
    ax.set_title("Negative association lowers the variance of $Z$", loc="left")
    fig.tight_layout()
    save(fig, "fig5_negative_association")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--resimulate", action="store_true")
    ap.add_argument("--only", nargs="*", default=None)
    args = ap.parse_args()
    figs = {"tails": lambda: fig_tails(args.resimulate), "rates": fig_rates, "constants": fig_constants,
            "needed": fig_registers_needed, "na": fig_negative_association}
    for name, fn in figs.items():
        if args.only is None or name in args.only:
            fn()
