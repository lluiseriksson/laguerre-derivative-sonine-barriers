"""
Generate 3 publication-quality 300-DPI figures for mo-109906 (Laguerre L_n^(1)
Derivative Bounds via Sonine-Polya Lyapunov Energies) from verified JSON certificates.
"""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "figure.dpi": 300,
    }
)


def load_cert(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


def eval_L1_and_dL1(n: int, xs: np.ndarray):
    # Compute L_n^(1)(x) and L_n^(1)'(x) via exact recurrence
    L_prev = np.zeros_like(xs, dtype=np.float64)
    L_curr = np.ones_like(xs, dtype=np.float64)
    d_prev = np.zeros_like(xs, dtype=np.float64)
    d_curr = np.zeros_like(xs, dtype=np.float64)
    for k in range(n):
        c_prev = (k + 1) if k >= 1 else 0
        L_next = ((2 * k + 2 - xs) * L_curr - c_prev * L_prev) / (k + 1)
        d_next = ((2 * k + 2 - xs) * d_curr - L_curr - c_prev * d_prev) / (k + 1)
        L_prev, L_curr = L_curr, L_next
        d_prev, d_curr = d_curr, d_next
    return L_curr, d_curr


def make_fig1():
    """Fig 1: Sonine-Polya Lyapunov Theta_n(x) Decay on (0, 2] & Crossover Window (2, 3)."""
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left: Normalized Theta_n(x) = (L_n^(1)'(x))^2 + (n/x)*L_n^(1)(x)^2 on (0.05, 3.5] for n=6, 10
    ax = axes[0]
    xs = np.linspace(0.08, 3.2, 600)
    for n, col in [(6, "#1565c0"), (10, "#c62828")]:
        y, dy = eval_L1_and_dL1(n, xs)
        theta = dy * dy + (n / xs) * y * y
        # Normalize by Theta_n(2) for crisp comparison
        y2, dy2 = eval_L1_and_dL1(n, np.array([2.0]))
        th2 = float((dy2 * dy2 + (n / 2.0) * y2 * y2)[0])
        ax.plot(xs, theta / th2, lw=2.0, color=col, label=rf"$\Theta_{{{n}}}(x) / \Theta_{{{n}}}(2)$")
    ax.axvline(2.0, color="#263238", ls="--", lw=1.3, label=r"$x = 2$ ($\Theta_n' \leq 0$ on $(0, 2]$)")
    ax.axvspan(0.08, 2.0, color="#bbdefb", alpha=0.25)
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"Normalized Sonine energy $\Theta_n(x)/\Theta_n(2)$")
    ax.set_ylim(0, 6.5)
    ax.set_title(r"Monotone Decay of $\Theta_n(x)$ on $(0, 2]$ (R1.H3 Barrier)")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper right", frameon=True)

    # Right: Root derivatives for n=15 across [0, 12] showing decrease <=2, dip in (2,3), rise >=3
    ax = axes[1]
    c15 = load_cert("C15")
    ex15 = [e for e in c15["examples"] if e["n"] == 15][0]["first_6_roots"]
    rs = [float(r["r"]) for r in ex15]
    d2 = [float(r["dL_sq"]) for r in ex15]
    ax.axvspan(0, 2.0, color="#e3f2fd", alpha=0.65, label=r"$(0, 2]$ (R1.H3: strictly $\downarrow$)")
    ax.axvspan(2.0, 3.0, color="#fff8e1", alpha=0.8, label=r"$(2, 3)$ turning window")
    ax.axvspan(3.0, 6.2, color="#ffebee", alpha=0.5, label=r"$[3, \infty)$ (R1.H4: strictly $\uparrow$)")
    ax.plot(rs, d2, "o-", color="#1565c0", ms=6.0, lw=1.9)
    for r_i, v_i in zip(rs, d2):
        ax.text(r_i, v_i + 1.8, f"{v_i:.1f}", ha="center", va="bottom", fontsize=7.8)
    ax.set_xlim(0, 6.2)
    ax.set_ylim(0, max(d2) * 1.24)
    ax.set_xlabel(r"First 6 roots $r_i$ of $L_{15}^{(1)}(x)$")
    ax.set_ylabel(r"$(L_{15}^{(1)}{}'(r_i))^2$")
    ax.set_title(r"Root-Derivative Profile Across $(0, 2]$, $(2, 3)$, and $[3, \infty)$ ($n=15$)")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper center", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_laguerre_sonine_lyapunov.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Fig 2: Normalized Min Derivative Ratio vs Exact Constant K^2 = 1/8 & Dual Cutoff."""
    c05 = load_cert("C05")
    c06 = load_cert("C06")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left: min_r |L_n^(1)'(r)|^2 / (n+1)^{3/2} across n=1..20 vs K = 1/sqrt(8)
    ax = axes[0]
    rows = c05["per_n"]
    ns = [r["n"] for r in rows]
    k_vals = [math.sqrt(float(r["min_ratio_sq"])) for r in rows]
    k_sharp = 1.0 / math.sqrt(8.0)
    ax.plot(ns, k_vals, "o-", color="#1565c0", ms=4.8, lw=1.8, label=r"$\min_r |L_n^{(1)}{}'(r)| / (n+1)^{3/4}$")
    ax.axhline(k_sharp, color="#c62828", ls="--", lw=1.6, label=rf"Sharp bound $K = 1/\sqrt{{8}} \approx {k_sharp:.4f}$ ($n=1,r=2$)")
    ax.set_xlabel("Degree $n$")
    ax.set_ylabel(r"Normalized minimal derivative")
    ax.set_ylim(0.32, 0.62)
    ax.set_xticks(range(2, 21, 2))
    ax.set_title(r"Minimal Root Derivative Ratio Across Degrees $n = 1 \dots 20$")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper right", frameon=True)

    # Right: Argmin root location r_* stays strictly inside turning window (1, 3)
    ax = axes[1]
    r6 = c06["rows"]
    ns6 = [r["n"] for r in r6]
    xs6 = [float(r["argmin_x"]) for r in r6]
    ax.axhspan(2.0, 3.36, color="#fff8e1", alpha=0.85, label=r"Turning window $(2, 3.36]$ ($n \geq 3$)")
    ax.axhline(2.0, color="#1565c0", ls=":", lw=1.2)
    ax.axhline(3.0, color="#c62828", ls=":", lw=1.2)
    ax.plot(ns6, xs6, "s-", color="#2e7d32", ms=4.8, lw=1.7, label=r"Root $r_*$ minimizing $|L_n^{(1)}{}'(r)|$")
    ax.set_xlabel("Degree $n$")
    ax.set_ylabel(r"Minimizing root $r_*$")
    ax.set_ylim(1.2, 5.1)
    ax.set_xticks(range(2, 21, 2))
    ax.set_title(r"Global Minimizer Localization ($r_* \in (1.79, 3.36)$ for $n \geq 3$)")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="upper right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_derivative_profile_and_k_bound.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Fig 3: Root Counts per Regime ((0,2], (2,3), [3, inf)) & First-Root Bessel Scaling."""
    c02 = load_cert("C02")
    c14 = load_cert("C14")

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3))

    # Left: Stacked count of roots in (0, 2], (2, 3), [3, inf) for n=1..20
    ax = axes[0]
    s = c02["summary"]
    ns = [r["n"] for r in s]
    c_le2 = np.array([r["count_le_2"] for r in s])
    c_mid = np.array([r["count_mid_2_3"] for r in s])
    c_ge3 = np.array([r["count_ge_3"] for r in s])
    ax.bar(ns, c_le2, color="#1565c0", edgecolor="#263238", lw=0.6, label=r"Roots in $(0, 2]$ (R1.H3)")
    ax.bar(ns, c_mid, bottom=c_le2, color="#ffb300", edgecolor="#263238", lw=0.6, label=r"Roots in $(2, 3)$")
    ax.bar(ns, c_ge3, bottom=c_le2 + c_mid, color="#90a4ae", edgecolor="#263238", lw=0.6, label=r"Roots in $[3, \infty)$ (R1.H4)")
    ax.set_xlabel("Degree $n$")
    ax.set_ylabel("Root count")
    ax.set_xticks(range(2, 21, 2))
    ax.set_title(r"Exact Sturm Partition of Roots of $L_n^{(1)}(x)$ ($n = 1 \dots 20$)")
    ax.grid(axis="y", alpha=0.25, ls="--")
    ax.legend(loc="upper left", frameon=True)

    # Right: First root Bessel scaling (n+1)*r_1 -> j_{1,1}^2 / 4 ~ 3.6705
    ax = axes[1]
    r14 = c14["rows"]
    ns14 = [r["n"] for r in r14]
    sc14 = [float(r["n_plus_1_times_r1"]) for r in r14]
    bessel_lim = (3.83170597 ** 2) / 4.0
    ax.plot(ns14, sc14, "o-", color="#1565c0", ms=4.5, lw=1.8, label=r"$(n+1)\cdot r_1$ (exact dyadic midpoint)")
    ax.axhline(bessel_lim, color="#c62828", ls="--", lw=1.5, label=rf"Bessel asymptote $j_{{1,1}}^2/4 \approx {bessel_lim:.4f}$")
    ax.axhline(4.0, color="#455a64", ls=":", lw=1.2, label=r"Exact ceiling $4.0$ ($n \geq 1$)")
    ax.set_xlabel("Degree $n$")
    ax.set_ylabel(r"$(n+1) r_1$")
    ax.set_ylim(3.45, 4.15)
    ax.set_xticks(range(2, 21, 2))
    ax.set_title(r"Smallest Root Scaling $(n+1) r_1$ Toward $j_{1,1}^2 / 4$")
    ax.grid(alpha=0.25, ls="--")
    ax.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_root_regimes_and_viete_spectrum.png", bbox_inches="tight")
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
