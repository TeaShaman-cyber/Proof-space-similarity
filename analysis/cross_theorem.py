#!/usr/bin/env python3
"""Exploratory (post hoc): similarities between proofs of *different* theorems.
For the non-TED measures, compares within-theorem with cross-theorem mean
similarity, and lists the most similar cross-theorem pair under each measure.
Writes results/lean_cross_theorem.{json,tex}."""
import itertools, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_study as L

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
proofs, nodes, outdeg, irr = L.load(os.path.join(ROOT, "export", "proofs.json"), os.path.join(ROOT, "ProofDist"))
ctx = L.Ctx(proofs, nodes, outdeg, irr, False)
P = [p for p in proofs if p.role != "alpha"]
MS = [("Dependency-Jaccard", L.m_dep_jaccard), ("Direct-premises", L.m_premises),
      ("Vocabulary", L.m_vocab), ("Rule-profile", L.m_rule),
      ("Binder-profile", L.m_binders), ("Module-EMD", L.m_module_emd)]
NAME = {"primes": "Primes", "sqrt2": "$\\sqrt2$", "gauss": "Gauss"}
out, rows = {}, []
for name, f in MS:
    within = [1 - f(ctx, a, b) for a, b in itertools.combinations(P, 2) if a.theorem == b.theorem]
    cross = [(1 - f(ctx, a, b), a, b) for a, b in itertools.combinations(P, 2) if a.theorem != b.theorem]
    s, a, b = max(cross, key=lambda r: r[0])
    mw, mc = sum(within) / len(within), sum(r[0] for r in cross) / len(cross)
    out[name] = {"within_mean": mw, "cross_mean": mc, "n_within": len(within), "n_cross": len(cross),
                 "top_cross_pair": [f"{a.theorem}:{a.label}", f"{b.theorem}:{b.label}"], "top_cross_sim": s}
    lab = lambda p: f"{p.label.replace(chr(39), '$' + chr(39) + '$').replace('+', '$^{+}$')} ({NAME[p.theorem]})"
    rows.append((name, mw, mc, f"{lab(a)} -- {lab(b)}", s))
json.dump(out, open(os.path.join(ROOT, "results", "lean_cross_theorem.json"), "w"), indent=1)
with open(os.path.join(ROOT, "results", "lean_cross_theorem.tex"), "w") as f:
    f.write("\\begin{tabular}{lccll}\n\\toprule\nMeasure & within & across & most similar cross-theorem pair & $s$\\\\\n\\midrule\n")
    for name, mw, mc, pair, s in rows:
        f.write(f"{name} & {mw:.2f} & {mc:.2f} & {pair} & {s:.2f}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n")
for r in rows:
    print("%-20s within %.2f  across %.2f  top %s  %.2f" % r)
