#!/usr/bin/env python3
"""Dot plot of similarity per metric for the three intuitive pairs
(reads results/similarity_main.csv; writes results/fig_similarity.pdf/.png).
Requires matplotlib (optional; the rest of the codepack is stdlib-only)."""
import csv
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.reader(open(os.path.join(HERE, "results", "similarity_main.csv"), encoding="utf-8")))[1:]
labels = [f"{r[0]}  ({r[1]})" for r in rows]
vals = [[float(x) for x in r[2:5]] for r in rows]

series = [("(E, E′)  same", "#2a78d6", "o"),
          ("(E, G)  similar", "#eb6834", "s"),
          ("(E, F)  dissimilar", "#1baf7a", "D")]

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8.5})
fig, ax = plt.subplots(figsize=(7.2, 7.0))
fig.patch.set_facecolor("#fcfcfb")
ax.set_facecolor("#fcfcfb")
n = len(rows)
ys = list(range(n))[::-1]
for k, (name, col, mk) in enumerate(series):
    ax.scatter([v[k] for v in vals], [y + (1 - k) * 0.22 for y in ys], s=46, c=col, marker=mk, label=name,
               edgecolors="#fcfcfb", linewidths=1.5, zorder=3)
for y, v in zip(ys, vals):
    ax.plot([min(v), max(v)], [y, y], color="#e3e2dd", lw=6, solid_capstyle="round", zorder=1)
# group separators
groups = [r[1] for r in rows]
for idx in range(1, n):
    if groups[idx] != groups[idx - 1]:
        ax.axhline(ys[idx] + 0.5, color="#e6e5e0", lw=0.8, zorder=0)
ax.set_yticks(ys)
ax.set_yticklabels(labels, color="#0b0b0b")
ax.set_xlim(-0.03, 1.03)
ax.set_xlabel("similarity  s = 1 − d", color="#52514e")
ax.grid(axis="x", color="#ecebe6", lw=0.6, zorder=0)
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
ax.spines["bottom"].set_color("#b5b4ae")
ax.tick_params(axis="y", length=0)
ax.tick_params(axis="x", colors="#52514e")
ax.legend(loc="upper center", bbox_to_anchor=(0.35, 1.07), ncol=3, frameon=False)
fig.tight_layout()
out = os.path.join(HERE, "results")
fig.savefig(os.path.join(out, "fig_similarity.pdf"))
fig.savefig(os.path.join(out, "fig_similarity.png"), dpi=200)
print("wrote results/fig_similarity.pdf")
