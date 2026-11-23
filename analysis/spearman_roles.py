#!/usr/bin/env python3
"""Spearman correlation between each measure's similarity-to-base and the
stipulated role ordering (same = finer = 3, similar = 2, dissimilar = 1),
per theorem and pooled over the three theorems. Also: a variant that
excludes the 'finer' proofs. Writes results/lean_spearman_roles.{csv,tex,md}.
Exploratory; ties handled by average ranks; a permutation p-value is given
for the pooled correlation."""
import csv, math, os, random

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROLE = {"same": 3, "finer": 3, "similar": 2, "dissimilar": 1}
THMS = ["primes", "sqrt2", "gauss"]


def ranks(x):
    order = sorted(range(len(x)), key=lambda i: x[i])
    r = [0.0] * len(x)
    i = 0
    while i < len(x):
        j = i
        while j + 1 < len(x) and x[order[j + 1]] == x[order[i]]:
            j += 1
        for k in range(i, j + 1):
            r[order[k]] = (i + j) / 2 + 1
        i = j + 1
    return r


def spearman(x, y):
    rx, ry = ranks(x), ranks(y)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    sxy = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    sx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    sy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return float("nan") if sx == 0 or sy == 0 else sxy / (sx * sy)


def perm_p(x, y, n=20000, seed=0):
    rho = spearman(x, y)
    if math.isnan(rho):
        return float("nan")
    rnd, yy, hits = random.Random(seed), list(y), 0
    for _ in range(n):
        rnd.shuffle(yy)
        if spearman(x, yy) >= rho - 1e-12:
            hits += 1
    return (hits + 1) / (n + 1)


data = {}   # metric -> list of (theorem, role, similarity)
for t in THMS:
    rows = list(csv.reader(open(os.path.join(ROOT, "results", f"lean_similarity_{t}.csv"), encoding="utf-8")))
    roles = [h.split("[")[1].rstrip("]") for h in rows[0][2:]]
    for r in rows[1:]:
        for role, v in zip(roles, r[2:]):
            data.setdefault(r[0], []).append((t, role, float(v)))

out = []
for m, pts in data.items():
    rec = {"metric": m}
    for t in THMS:
        P = [p for p in pts if p[0] == t]
        rec[t] = spearman([p[2] for p in P], [ROLE[p[1]] for p in P])
    vals = [rec[t] for t in THMS if not math.isnan(rec[t])]
    rec["mean"] = sum(vals) / len(vals) if len(vals) == len(THMS) else float("nan")
    rec["pooled"] = spearman([p[2] for p in pts], [ROLE[p[1]] for p in pts])
    rec["p"] = perm_p([p[2] for p in pts], [ROLE[p[1]] for p in pts])
    Q = [p for p in pts if p[1] != "finer"]
    rec["pooled_nofiner"] = spearman([p[2] for p in Q], [ROLE[p[1]] for p in Q])
    out.append(rec)

cols = THMS + ["mean", "pooled", "pooled_nofiner"]
best = {c: max((r[c] for r in out if not math.isnan(r[c])), default=None) for c in cols}
fmt = lambda v: "—" if math.isnan(v) else f"{v:+.2f}"

with open(os.path.join(ROOT, "results", "lean_spearman_roles.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["metric"] + cols + ["perm_p_pooled"])
    for r in out:
        w.writerow([r["metric"]] + [fmt(r[c]) for c in cols] + [f"{r['p']:.4f}" if not math.isnan(r['p']) else "—"])

with open(os.path.join(ROOT, "results", "lean_spearman_roles.md"), "w", encoding="utf-8") as f:
    f.write("| Measure | Primes (n=6) | √2 (n=5) | Gauss (n=5) | Mean of 3 | Pooled (n=16) | p (perm.) | Pooled, excl. finer (n=13) |\n|---|---|---|---|---|---|---|---|\n")
    for r in out:
        cells = []
        for c in cols:
            s = fmt(r[c])
            if not math.isnan(r[c]) and abs(r[c] - best[c]) < 1e-9:
                s = f"**{s}**"
            cells.append(s)
        p = "—" if math.isnan(r["p"]) else (f"{r['p']:.3f}" if r["p"] >= 0.001 else "<0.001")
        f.write(f"| {r['metric']} | " + " | ".join(cells[:5]) + f" | {p} | {cells[5]} |\n")

with open(os.path.join(ROOT, "results", "lean_spearman_roles.tex"), "w") as f:
    f.write("\\begin{tabular}{lccccccc}\n\\toprule\nMeasure & Primes & $\\sqrt2$ & Gauss & Mean & Pooled & $p$ & Pooled (no finer)\\\\\n\\midrule\n")
    for r in out:
        cells = []
        for c in cols:
            s = "--" if math.isnan(r[c]) else f"${r[c]:+.2f}$"
            if not math.isnan(r[c]) and abs(r[c] - best[c]) < 1e-9:
                s = "\\textbf{" + s.replace("$", "") + "}"
                s = "$\\mathbf{" + f"{r[c]:+.2f}" + "}$"
            cells.append(s)
        p = "--" if math.isnan(r["p"]) else (f"{r['p']:.3f}" if r["p"] >= 0.001 else "$<0.001$")
        f.write(f"{r['metric'].replace('&', chr(92)+'&')} & " + " & ".join(cells[:5]) + f" & {p} & {cells[5]}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n")
print(open(os.path.join(ROOT, "results", "lean_spearman_roles.md"), encoding="utf-8").read())
