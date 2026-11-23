#!/usr/bin/env python3
"""Radar plots: similarity of each proof to its theorem's base proof, one axis
per measure, one panel per theorem. Reads results/lean_similarity_*.csv and
writes results/fig_radar.pdf and results/fig_radar.png. Needs matplotlib.

Measures that are constant in the Lean study (Kernel-defeq, Axiom-profile,
Shortest 2-cell) are left out."""
import csv
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys

VERTICAL = "--vertical" in sys.argv   # stacked layout used in the paper

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DROP = {"Kernel-defeq", "Axiom-profile", "Shortest 2-cell"}
COLORS = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#6250d6"]
STYLES = ["-", "--", "-.", ":", (0, (5, 1, 1, 1)), (0, (3, 1, 1, 1, 1, 1))]
MARKERS = ["o", "s", "D", "^", "v", "P"]
TITLES = {"primes": "Infinitude of primes (base E)",
          "sqrt2": "√2 irrational (base P)",
          "gauss": "Gauss's sum (base I)"}
SHORT = {"Dependency-Jaccard": "Dep-Jaccard", "Dependency-GED": "Dep-GED",
         "Typeclass-footprint": "Typeclasses", "Identification-level": "Id-level",
         "Direct-premises": "Premises", "Binder-profile": "Binders"}

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9 if VERTICAL else 8})
if VERTICAL:
    fig, axes = plt.subplots(3, 1, figsize=(7.2, 20), subplot_kw={"projection": "polar"})
else:
    fig, axes = plt.subplots(1, 3, figsize=(15, 5.6), subplot_kw={"projection": "polar"})
fig.patch.set_facecolor("#fcfcfb")
for ax, thm in zip(axes, ["primes", "sqrt2", "gauss"]):
    rows = list(csv.reader(open(os.path.join(ROOT, "results", f"lean_similarity_{thm}.csv"), encoding="utf-8")))
    header, body = rows[0], [r for r in rows[1:] if r[0] not in DROP]
    labels = [SHORT.get(r[0], r[0]) for r in body]
    n = len(labels)
    ang = [2 * math.pi * k / n for k in range(n)] + [0]
    ax.set_facecolor("#fcfcfb")
    seen = {"similar": 0, "dissimilar": 0}
    for j, col in enumerate(header[2:]):
        # column header like "s(E,E') [same]"; colour and style follow the role,
        # so the same role looks the same in every panel
        name = col.split(",")[1].split(")")[0]
        role = col.split("[")[1].rstrip("]")
        if role in seen:
            slot = {"similar": 2, "dissimilar": 4}[role] + seen[role]
            seen[role] += 1
        else:
            slot = {"same": 0, "finer": 1}[role]
        vals = [float(r[2 + j]) for r in body]
        vals += vals[:1]
        ax.plot(ang, vals, color=COLORS[slot], lw=1.8, ls=STYLES[slot], marker=MARKERS[slot], ms=3.5,
                label=f"{name}  ({role})", zorder=3)
        ax.fill(ang, vals, color=COLORS[slot], alpha=0.06, zorder=2)
    ax.set_xticks(ang[:-1])
    ax.set_xticklabels(labels, color="#0b0b0b", fontsize=9.5 if VERTICAL else 7.5)
    ax.set_ylim(0, 1)
    ax.set_rlabel_position(-100)
    ax.set_yticks([0.25, 0.5, 0.75, 1.0])
    ax.set_yticklabels(["0.25", "0.5", "0.75", "1"], color="#52514e", fontsize=6.5)
    ax.grid(color="#e3e2dd", lw=0.7)
    ax.spines["polar"].set_color("#d6d5d0")
    ax.set_title(TITLES[thm], pad=22, fontsize=10.5, color="#0b0b0b")
    ax.legend(loc="center left" if VERTICAL else "upper center", bbox_to_anchor=(1.12, 0.5) if VERTICAL else (0.5, -0.08), ncol=1 if VERTICAL else 3, frameon=False, fontsize=9 if VERTICAL else 7.5)
if not VERTICAL:
    fig.suptitle("Similarity to the base proof under each measure (outer = more similar)", y=0.99,
                 fontsize=11, color="#52514e")
fig.tight_layout()
stem = "fig_radar_vertical" if VERTICAL else "fig_radar"
fig.savefig(os.path.join(ROOT, "results", stem + ".pdf"), bbox_inches="tight")
fig.savefig(os.path.join(ROOT, "results", stem + ".png"), dpi=200, bbox_inches="tight")
print(f"wrote results/{stem}.pdf and .png")
