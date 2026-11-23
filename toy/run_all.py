#!/usr/bin/env python3
"""
run_all.py -- reproduce every number in the manuscript.

    python3 run_all.py            # writes results/*.csv, *.tex, *.json, summary.md

Pure standard library (Python >= 3.9).
"""
import csv
import itertools
import json
import math
import os
import zlib

from proofdist.proofs import PROOFS, DESCRIPTIONS, MAIN_PAIRS, alpha_variant, CLAIM
from proofdist.metrics import (make_profile, registry, LEVELS, TEST_SETS,
                               two_cell_length, C as clen)
from proofdist.properties import PROPERTIES, evaluate
from proofdist.logic import (normalize, proof_tree, tree_size, serialize,
                             canonical)
from proofdist import library
from proofdist.semantics import run

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)


def tex_name(s):
    return (s.replace("α", r"$\alpha$").replace("&", r"\&")
             .replace("E'", "E$'$").replace("E+", "E$^{+}$"))


def pname(s):
    return {"E": "E", "E'": "E$'$", "E+": "E$^{+}$", "G": "G", "F": "F"}[s]


def text_of(nm):
    with open(os.path.join(HERE, "texts", f"{nm}.txt"), encoding="utf-8") as f:
        return f.read()


def main():
    P = {nm: make_profile(nm, M, text_of(nm)) for nm, M in PROOFS.items()}
    alphaE = make_profile("αE", alpha_variant(PROOFS["E"]), text_of("E"))
    metrics = registry(list(P.values()))

    # ------------------------------------------------------------ similarity tables
    cols = MAIN_PAIRS + [("E", "E+", "same (finer encoding)")]
    main_rows = []
    for m in metrics:
        ds = [m.fn(P[a], P[b]) for a, b, _ in cols]
        ss = [0.0 if d == math.inf else 1 - d for d in ds]
        order = ss[0] > ss[1] > ss[2]
        partial = ss[0] > max(ss[1], ss[2])
        main_rows.append((m, ss, ds, "Y" if order else ("P" if partial else "N")))

    with open(os.path.join(RES, "similarity_main.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["metric", "group"] + [f"s({a},{b}) [{c}]" for a, b, c in cols] + ["intuitive order"])
        for m, ss, ds, o in main_rows:
            w.writerow([m.name, m.group] + [f"{s:.3f}" for s in ss] + [o])

    sym = {"Y": r"\cmark", "N": r"\xmark", "P": r"\pmark"}
    with open(os.path.join(RES, "similarity_main.tex"), "w") as f:
        f.write("\\begin{tabular}{l ccc c c}\n\\toprule\n")
        f.write(" & \\multicolumn{3}{c}{similarity $s=1-d$} & & robustness\\\\\n\\cmidrule(lr){2-4}\\cmidrule(lr){6-6}\n")
        f.write("Metric (Group) & (E,E$'$) & (E,G) & (E,F) & order & (E,E$^{+}$)\\\\\n")
        f.write(" & \\emph{same} & \\emph{similar} & \\emph{dissimilar} & & \\emph{same}\\\\\n\\midrule\n")
        last = None
        for m, ss, ds, o in main_rows:
            if last and m.group != last:
                f.write("\\addlinespace\n")
            last = m.group
            f.write(f"{tex_name(m.name)} ({tex_name(m.group)}) & "
                    + " & ".join(f"{s:.3f}" for s in ss[:3])
                    + f" & {sym[o]} & {ss[3]:.3f}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # all pairs
    names = list(P)
    pairs = list(itertools.combinations(names, 2))
    with open(os.path.join(RES, "distance_all_pairs.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["metric", "group"] + [f"d({a},{b})" for a, b in pairs])
        for m in metrics:
            w.writerow([m.name, m.group] + [f"{m.fn(P[a], P[b]):.3f}" for a, b in pairs])
    with open(os.path.join(RES, "distance_all_pairs.tex"), "w") as f:
        f.write("\\begin{tabular}{l" + "c" * len(pairs) + "}\n\\toprule\n")
        f.write("Metric & " + " & ".join(f"{pname(a)},{pname(b)}" for a, b in pairs) + "\\\\\n\\midrule\n")
        for m in metrics:
            vals = []
            for a, b in pairs:
                d = m.fn(P[a], P[b])
                vals.append("$\\infty$" if d == math.inf else f"{d:.2f}")
            f.write(f"{tex_name(m.name)} & " + " & ".join(vals) + "\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ------------------------------------------------------------ properties
    prop_rows, evidence = [], {}
    for m in metrics:
        marks, ev = evaluate(m, P, alphaE)
        prop_rows.append((m, marks))
        evidence[m.name] = ev
    with open(os.path.join(RES, "properties.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["metric", "group"] + [f"{pid} {nm}" for pid, nm, _, _ in PROPERTIES] + ["score"])
        for m, marks in prop_rows:
            sc = sum({"Y": 1, "P": 0.5, "N": 0}[marks[p[0]]] for p in PROPERTIES)
            w.writerow([m.name, m.group] + [marks[p[0]] for p in PROPERTIES] + [sc])
    with open(os.path.join(RES, "properties.tex"), "w") as f:
        f.write("\\begin{tabular}{l" + "c" * len(PROPERTIES) + "c}\n\\toprule\n")
        f.write("Metric (Group) & " + " & ".join(p[0] for p in PROPERTIES) + " & score\\\\\n\\midrule\n")
        last = None
        for m, marks in prop_rows:
            if last and m.group != last:
                f.write("\\addlinespace\n")
            last = m.group
            sc = sum({"Y": 1, "P": 0.5, "N": 0}[marks[p[0]]] for p in PROPERTIES)
            f.write(f"{tex_name(m.name)} ({tex_name(m.group)}) & "
                    + " & ".join(sym[marks[p[0]]] for p in PROPERTIES) + f" & {sc:g}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")
    with open(os.path.join(RES, "property_evidence.json"), "w", encoding="utf-8") as f:
        json.dump(evidence, f, indent=1, ensure_ascii=False)

    # ------------------------------------------------------------ proof facts
    facts = {}
    for nm, Pr in P.items():
        facts[nm] = {
            "description": DESCRIPTIONS[nm],
            "raw_size": tree_size(proof_tree(Pr.term)),
            "nf_size": tree_size(proof_tree(Pr.nf)),
            "nf_steps": Pr.nf_steps,
            "lemmas": sorted(set(Pr.lemmas)),
            "hypotheses_used": sorted(Pr.hyps),
            "strength_level": Pr.strength,
            "strength": library.STRENGTH_SCALE[Pr.strength],
            "n_links": len(Pr.links),
            "n_dep_nodes": len(Pr.dep_nodes),
            "n_reducts": len(Pr.reducts),
            "witness_examples": {str(sorted(S)): Pr.witnesses[S] for S in
                                 [frozenset(), frozenset({2}), frozenset({2, 3}),
                                  frozenset({2, 3, 5, 7}), frozenset({3, 5, 17})]},
            "trace_examples": {str(sorted(S)): list(Pr.traces[S]) for S in
                               [frozenset({2, 3}), frozenset({2, 3, 5, 7}), frozenset({3, 5, 17})]},
            "msc": Pr.msc,
            "signature": sorted(Pr.signature),
        }
    with open(os.path.join(RES, "proof_facts.json"), "w", encoding="utf-8") as f:
        json.dump(facts, f, indent=1, ensure_ascii=False)

    with open(os.path.join(RES, "proof_facts.tex"), "w") as f:
        f.write("\\begin{tabular}{lccccccl}\n\\toprule\n")
        f.write("Proof & $|M|$ & $|\\mathrm{nf}(M)|$ & steps & lemmas & deps & reducts & nominal strength\\\\\n\\midrule\n")
        for nm in names:
            x = facts[nm]
            st = x["strength"].replace("Δ", "$\\Delta$").replace("IΔ0", "I$\\Delta_0$")
            st = {"IΔ0+exp": "I$\\Delta_0$+exp", "third-order arithmetic": "third-order"}.get(x["strength"], st)
            f.write(f"{pname(nm)} & {x['raw_size']} & {x['nf_size']} & {x['nf_steps']} & "
                    f"{len(x['lemmas'])} & {x['n_dep_nodes']} & {x['n_reducts']} & {st}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ------------------------------------------------------------ lemma library table
    with open(os.path.join(RES, "library.tex"), "w") as f:
        f.write("\\begin{tabular}{l p{6.2cm} l l}\n\\toprule\nLemma & Content & MSC & used by\\\\\n\\midrule\n")
        for nm, lem in library.LIBRARY.items():
            if lem.formula is None:
                continue
            users = [pname(k) for k in names if nm in P[k].lemmas]
            f.write(f"\\texttt{{{nm.replace('_', chr(92) + '_')}}} & {lem.note.replace('\\\\', '$\\setminus$')} & "
                    f"{', '.join(lem.msc)} & {', '.join(users)}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ------------------------------------------------------------ directed compression
    def cond(x, y):  # normalised C(y|x) ~ (C(xy)-C(x))/C(y)
        bx, by = x.encode(), y.encode()
        return (clen(bx + by) - clen(bx)) / clen(by)
    with open(os.path.join(RES, "directed_compression.tex"), "w") as f:
        f.write("\\begin{tabular}{lcccc}\n\\toprule\n")
        f.write("Pair $(A,B)$ & $\\hat K(B\\mid A)$ text & $\\hat K(A\\mid B)$ text & $\\hat K(B\\mid A)$ term & $\\hat K(A\\mid B)$ term\\\\\n\\midrule\n")
        for a, b, _ in cols:
            ta, tb = P[a].text, P[b].text
            sa, sb = serialize(P[a].nf), serialize(P[b].nf)
            f.write(f"({pname(a)},{pname(b)}) & {cond(ta, tb):.3f} & {cond(tb, ta):.3f} & "
                    f"{cond(sa, sb):.3f} & {cond(sb, sa):.3f}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ------------------------------------------------------------ sensitivity
    # realizer of 'open_unbounded' picks the first progression element > n;
    # variant: pick the second one (x + 2b).  How much does d_witness(E,F) move?
    orig = library.LIBRARY["open_unbounded"].realizer

    def variant(X):
        def w(op):
            def wx(xx):
                def wm(m):
                    def wn(nn):
                        bb, k = op(xx), 2
                        while xx + k * bb <= nn:
                            k += 1
                        return (xx + k * bb, (None, None))
                    return wn
                return wm
            return wx
        return w
    sens = {}
    for label, real in [("first element (x+b)", orig), ("second element (x+2b)", variant)]:
        library.LIBRARY["open_unbounded"].realizer = real
        diff = sum(run(PROOFS["F"], S)[0] != P["E"].witnesses[S] for S in TEST_SETS) / len(TEST_SETS)
        exF = {str(sorted(S)): run(PROOFS["F"], S)[0] for S in [frozenset({2, 3}), frozenset({2, 3, 5, 7})]}
        sens[label] = (diff, exF)
    library.LIBRARY["open_unbounded"].realizer = orig
    with open(os.path.join(RES, "sensitivity.json"), "w") as f:
        json.dump(sens, f, indent=1)

    # ------------------------------------------------------------ id-levels
    idm = metrics[-1].fn
    levels = {f"{a},{b}": LEVELS[idm.level(P[a], P[b])] for a, b in pairs}
    with open(os.path.join(RES, "identification_levels.json"), "w", encoding="utf-8") as f:
        json.dump(levels, f, indent=1, ensure_ascii=False)

    # ------------------------------------------------------------ normal forms
    with open(os.path.join(RES, "normal_forms.txt"), "w", encoding="utf-8") as f:
        for nm in names:
            f.write(f"== {nm}: {DESCRIPTIONS[nm]}\n{serialize(P[nm].nf)}\n\n")

    # ------------------------------------------------------------ summary
    with open(os.path.join(RES, "summary.md"), "w", encoding="utf-8") as f:
        f.write("# Similarity scores (s = 1 - d)\n\n| Metric (Group) | (E,E') same | (E,G) similar | (E,F) dissimilar | order | (E,E+) |\n|---|---|---|---|---|---|\n")
        for m, ss, ds, o in main_rows:
            f.write(f"| {m.label} | " + " | ".join(f"{s:.3f}" for s in ss[:3]) + f" | {o} | {ss[3]:.3f} |\n")
        f.write("\n# Properties\n\n| Metric (Group) | " + " | ".join(p[0] for p in PROPERTIES) + " |\n|---|" + "---|" * len(PROPERTIES) + "\n")
        for m, marks in prop_rows:
            f.write(f"| {m.label} | " + " | ".join(marks[p[0]] for p in PROPERTIES) + " |\n")
        f.write("\n" + "\n".join(f"- {pid} {nm}: {desc}" for pid, nm, desc, _ in PROPERTIES) + "\n")
        f.write(f"\nSensitivity (Herbrand-witness distance E vs F): {sens}\n")
        f.write(f"\nIdentification levels: {json.dumps(levels, ensure_ascii=False, indent=1)}\n")
    print(open(os.path.join(RES, "summary.md"), encoding="utf-8").read())


if __name__ == "__main__":
    main()
