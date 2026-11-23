#!/usr/bin/env python3
"""Post-hoc sensitivity analysis (not pre-registered): Module-EMD with
(i) Init/Std/Lean/Mathlib.Tactic modules removed and (ii) constants weighted by
inverse document frequency across all proofs, so that ubiquitous bookkeeping
lemmas (casts, simp lemmas) do not dominate the area profile."""
import json, math, os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_study import module_emd

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d = json.load(open(os.path.join(ROOT, "export", "proofs.json")))
P = [p for p in d["proofs"] if p["role"] != "alpha"]
skip = ("Init", "Std", "Lean", "Mathlib.Tactic")
def names(p):
    return {c["name"]: c["module"] for c in p["consts"]
            if c["kind"] in ("thm", "def") and not c["module"].startswith(skip)}
df = Counter(n for p in P for n in names(p))
N = len(P)
def prof(p):
    c = Counter()
    for n, m in names(p).items():
        c[m] += math.log(N / df[n])
    return c
out = {}
rows = []
for t in ("primes", "sqrt2", "gauss"):
    G = [p for p in P if p["theorem"] == t]
    base = [p for p in G if p["role"] == "base"][0]
    for p in G:
        if p is base:
            continue
        s_plain = 1 - module_emd(Counter(c["module"] for c in p["consts"] if c["kind"] in ("thm", "def")),
                                 Counter(c["module"] for c in base["consts"] if c["kind"] in ("thm", "def")))
        s_idf = 1 - module_emd(prof(p), prof(base))
        rows.append((t, p["label"], p["role"], s_plain, s_idf))
os.makedirs(os.path.join(ROOT, "results"), exist_ok=True)
with open(os.path.join(ROOT, "results", "lean_posthoc_module_idf.tex"), "w") as f:
    f.write("\\begin{tabular}{lllcc}\n\\toprule\nTheorem & Proof & role & Module-EMD & Module-EMD (IDF)\\\\\n\\midrule\n")
    for t, l, r, a, b in rows:
        l2 = l.replace("'", "$'$").replace("+", "$^{+}$")
        f.write(f"{t} & {l2} & {r} & {a:.3f} & {b:.3f}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n")
for r in rows:
    print("%-7s %-3s %-10s plain %.3f  idf %.3f" % r)

# (iii) area profile over the full dependency closure rather than the direct constants
nodes = d["nodes"]
def closure_prof(p, depth=3):
    c = Counter()
    for i in p["closure"]:
        m = nodes[i]["module"]
        if m.startswith("Mathlib."):
            c[".".join(m.split(".")[:depth])] += 1
    return c
rows2 = []
for t in ("primes", "sqrt2", "gauss"):
    G = [p for p in P if p["theorem"] == t]
    base = [p for p in G if p["role"] == "base"][0]
    for p in G:
        if p is base:
            continue
        rows2.append((t, p["label"], p["role"], 1 - module_emd(closure_prof(p), closure_prof(base))))
print()
for r in rows2:
    print("%-7s %-3s %-10s closure-area %.3f" % r)
with open(os.path.join(ROOT, "results", "lean_posthoc_module_idf.tex"), "w") as f:
    f.write("\\begin{tabular}{lllccc}\n\\toprule\nTheorem & Proof & role & Module-EMD & IDF-weighted & closure-based\\\\\n\\midrule\n")
    for (t, l, r, a, b), (_, _, _, c) in zip(rows, rows2):
        l2 = l.replace("'", "$'$").replace("+", "$^{+}$")
        f.write(f"{t} & {l2} & {r} & {a:.3f} & {b:.3f} & {c:.3f}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n")
