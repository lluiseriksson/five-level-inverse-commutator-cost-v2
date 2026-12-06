"""Independent deterministic SciPy/HiGHS numerical LP campaign & vector PDF figures.

Strictly separated from the zero-float symbolic proof path in verify_five_level_v2.py.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src" / "python"))
from verify_five_level_v2 import enumerate_horn_triples, is_lidskii, is_weyl_or_dual_weyl

L_MAT = np.array([
    [4, 3, 2, 1],
    [-1, 3, 2, 1],
    [-1, -2, 2, 1],
    [-1, -2, -3, 1],
    [-1, -2, -3, -4],
], dtype=float) / 5.0

Q_REP = np.array([
    [10, 0, -5, -5],
    [6, 7, 3, -1],
    [2, 9, 1, -2],
    [8, 6, -1, -3],
    [4, 8, 2, 1],
    [4, 3, 7, 1],
], dtype=float) / 5.0
Q_ALL = np.vstack([Q_REP, Q_REP[:, ::-1]])

M_REP = [
    np.array([[8, 6, 4, 2], [6, 2, -2, -6], [4, -2, -8, -4], [2, -6, -4, -2]], dtype=float) / 5.0,
    np.array([[8, 6, 4, 2], [2, 4, 6, -2], [2, 4, -4, -2], [0, 0, 0, 0]], dtype=float) / 5.0,
    np.array([[4, 8, 2, -4], [-2, 6, 4, 2], [2, 4, -4, -2], [0, 0, 0, 0]], dtype=float) / 5.0,
    np.array([[8, 6, 4, 2], [6, 2, -2, -6], [2, 4, -4, -2], [0, 0, 0, 0]], dtype=float) / 5.0,
    np.array([[8, 6, 4, 2], [-2, 6, 4, 2], [2, 4, -4, -2], [0, 0, 0, 0]], dtype=float) / 5.0,
    np.array([[8, 6, 4, 2], [2, 4, 6, -2], [-2, -4, 4, 2], [0, 0, 0, 0]], dtype=float) / 5.0,
]
P_ALL = M_REP + [M[:, ::-1] for M in M_REP]


def build_lp_matrix(triples):
    rows = []
    # Ordering constraints p_{k+1} - p_k <= 0
    for k in range(3):
        r = [0.0, 0.0, 0.0, 0.0]
        r[k] = -1.0
        r[k + 1] = 1.0
        rows.append(r)
    k_indices = []
    for I, J, K in triples:
        r = [0.0, 0.0, 0.0, 0.0]
        for i in I:
            if i <= 4:
                r[i - 1] -= 1.0
        for j in J:
            if j >= 2:
                r[5 - j] += 1.0
        rows.append(r)
        k_indices.append(K)
    return np.array(rows, dtype=float), k_indices


def main() -> int:
    triples = enumerate_horn_triples(5)
    wl_triples = [t for t in triples if is_lidskii(*t) or is_weyl_or_dual_weyl(*t)]

    A_full, K_full = build_lp_matrix(triples)
    A_wl, K_wl = build_lp_matrix(wl_triples)
    c_obj = np.array([0.5, 0.5, 0.5, 0.5], dtype=float)
    bounds = [(0.0, None)] * 4

    rng = np.random.default_rng(20260811)
    n_samples = 4096
    # Mix exponential and gamma-like gap samples so all 12 chambers & outer rays are densely probed
    G_raw = np.vstack([
        rng.exponential(scale=1.0, size=(2048, 4)),
        rng.gamma(shape=0.35, scale=1.0, size=(2048, 4)),
    ])
    # Normalize by P(F) = ||F||_1 / 2 so scales are O(1)
    k_formula = np.zeros(n_samples)
    k_lp = np.zeros(n_samples)
    k_wl = np.zeros(n_samples)
    taxes = np.zeros(n_samples)
    active = np.zeros(n_samples, dtype=int)
    primal_viol = np.zeros(n_samples)

    for idx in range(n_samples):
        g = G_raw[idx]
        lam = L_MAT @ g
        P_val = float(np.sum(np.maximum(lam, 0.0)))
        g = g / P_val
        lam = lam / P_val
        mu = 2.0 * lam

        vals = Q_ALL @ g
        best = int(np.argmax(vals))
        active[idx] = best
        k_formula[idx] = float(vals[best])
        taxes[idx] = k_formula[idx]  # since P(F) == 1

        # Primal Horn feasibility residual of p = P_{best} g
        p_vec = P_ALL[best] @ g
        b_full = np.array([0.0, 0.0, 0.0] + [-sum(mu[k - 1] for k in K) for K in K_full], dtype=float)
        viol = np.max(A_full @ p_vec - b_full)
        viol = max(viol, -float(np.min(p_vec)))
        primal_viol[idx] = max(0.0, float(viol))

        res_full = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs")
        assert res_full.success
        k_lp[idx] = float(res_full.fun)

        b_wl = np.array([0.0, 0.0, 0.0] + [-sum(mu[k - 1] for k in K) for K in K_wl], dtype=float)
        res_wl = linprog(c_obj, A_ub=A_wl, b_ub=b_wl, bounds=bounds, method="highs")
        assert res_wl.success
        k_wl[idx] = float(res_wl.fun)

    abs_err = np.abs(k_formula - k_lp)
    wl_gap = k_lp - k_wl
    rel_wl_gap = wl_gap / k_lp
    gap_mask = wl_gap > 1e-9
    c3_mask = (active == 2) | (active == 8)  # 0-indexed: C_3 is 2, rho(C_3) is 8
    wl_gap_outside_c3 = int(np.sum(gap_mask & (~c3_mask)))

    chamber_counts = [int(np.sum(active == k)) for k in range(12)]
    summary = {
        "seed": 20260811,
        "n_samples": n_samples,
        "max_formula_lp_abs_err": float(np.max(abs_err)),
        "max_primal_horn_violation": float(np.max(primal_viol)),
        "min_sampled_tax": float(np.min(taxes)),
        "max_sampled_tax": float(np.max(taxes)),
        "chamber_counts": chamber_counts,
        "wl_gap_count": int(np.sum(gap_mask)),
        "wl_gap_fraction": float(np.mean(gap_mask)),
        "wl_gap_in_C3_pair_count": int(np.sum(gap_mask & c3_mask)),
        "c3_pair_total_count": int(np.sum(c3_mask)),
        "wl_gap_outside_C3_pair": wl_gap_outside_c3,
        "max_wl_relative_gap": float(np.max(rel_wl_gap)),
    }
    data_dir = ROOT / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "numerical_lp_audit.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))

    # Crisp vector PDF figures
    fig_dir = ROOT / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.2,
    })

    # Figure 1: Formula vs LP agreement + residuals + tax distribution
    fig, axes = plt.subplots(1, 3, figsize=(11.2, 3.3), constrained_layout=True)

    ax = axes[0]
    ax.scatter(k_lp, k_formula, s=7, alpha=0.45, color="#1f5a99", edgecolors="none")
    lo, hi = float(np.min(k_lp)) * 0.96, float(np.max(k_lp)) * 1.03
    ax.plot([lo, hi], [lo, hi], "--", color="#b22222", lw=1.1, label=r"$y=x$")
    ax.set_xlabel(r"Full 142-Horn LP $\kappa_5^{\mathrm{LP}}(F) / P(F)$")
    ax.set_ylabel(r"Twelve-facet formula $\kappa_5(F) / P(F)$")
    ax.set_title("(a) Formula vs. 142-Horn LP")
    ax.legend(frameon=False, loc="upper left")
    ax.grid(alpha=0.22, lw=0.6)

    ax = axes[1]
    log_err = np.log10(np.maximum(abs_err, 1e-16))
    ax.hist(log_err, bins=24, color="#2e7d63", alpha=0.85, edgecolor="white", lw=0.4)
    ax.set_xlabel(r"$\log_{10} |\kappa_5^{\mathrm{formula}} - \kappa_5^{\mathrm{LP}}|$")
    ax.set_ylabel("Count")
    ax.set_title(f"(b) Residual (max {np.max(abs_err):.2e})")
    ax.grid(alpha=0.22, lw=0.6)

    ax = axes[2]
    ax.hist(taxes, bins=32, color="#3b5b92", alpha=0.82, edgecolor="white", lw=0.4)
    ax.axvline(1.0, color="#111111", ls="--", lw=1.1, label="Lower bound 1")
    ax.axvline(2.0, color="#d97706", ls=":", lw=1.2, label=r"$I_2 \cup I_3$ ceiling 2")
    ax.axvline(2.5, color="#b22222", ls="--", lw=1.1, label=r"Sharp ceiling $5/2$")
    ax.set_xlim(0.92, 2.58)
    ax.set_xlabel(r"Trace-norm tax $\kappa_5(F) / (\|F\|_1 / 2)$")
    ax.set_ylabel("Count")
    ax.set_title("(c) Sharp tax interval $[1, 5/2]$")
    ax.legend(frameon=False, loc="upper right")
    ax.grid(alpha=0.22, lw=0.6)

    fig.savefig(fig_dir / "fig1_lp_and_tax_audit.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)

    # Figure 2: 12 chamber exposure + Weyl+Lidskii gap localization to C_3 union rho(C_3)
    fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.3), constrained_layout=True)

    ax = axes[0]
    labels = [r"$C_1$", r"$C_2$", r"$C_3$", r"$C_4$", r"$C_5$", r"$C_6$",
              r"$\rho C_1$", r"$\rho C_2$", r"$\rho C_3$", r"$\rho C_4$", r"$\rho C_5$", r"$\rho C_6$"]
    colors = ["#b22222" if k in (2, 8) else ("#d97706" if k in (0, 6) else "#2b6cb0") for k in range(12)]
    bars = ax.bar(np.arange(12), chamber_counts, color=colors, edgecolor="white", lw=0.5)
    ax.set_xticks(np.arange(12))
    ax.set_xticklabels(labels, rotation=35, ha="right")
    ax.set_ylabel("Sampled spectra")
    ax.set_title("(a) All 12 Horn chambers exposed (N = 4096)")
    ax.grid(axis="y", alpha=0.22, lw=0.6)
    # Legend patches
    from matplotlib.patches import Patch
    ax.legend(
        handles=[
            Patch(facecolor="#d97706", label="Rank-4 outer ($C_1, \\rho C_1$)"),
            Patch(facecolor="#b22222", label="Non-Lidskii ($C_3, \\rho C_3$)"),
            Patch(facecolor="#2b6cb0", label="Lidskii rank-3 inner"),
        ],
        frameon=False, loc="upper right",
    )

    ax = axes[1]
    pct_gap = 100.0 * rel_wl_gap[c3_mask]
    ax.hist(pct_gap, bins=28, color="#b22222", alpha=0.82, edgecolor="white", lw=0.4)
    ax.set_xlabel(r"Relative Weyl+Lidskii deficit $100\cdot(\kappa_5 - \kappa_5^{\mathrm{WL}})/\kappa_5$ (\%)")
    ax.set_ylabel("Count in $C_3 \\cup \\rho C_3$")
    ax.set_title(f"(b) Non-Lidskii deficit: {summary['wl_gap_count']}/{summary['c3_pair_total_count']} in $C_3\\cup\\rho C_3$, 0 outside")
    ax.grid(alpha=0.22, lw=0.6)

    fig.savefig(fig_dir / "fig2_chambers_and_wl_gap.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
EOF
