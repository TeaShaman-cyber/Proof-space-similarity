#!/usr/bin/env python3
"""
independence_check.py -- relative circularity / independence of proofs.

Lean's environment is acyclic, so no proof can depend on itself. A proof
can, however, depend on a *library version* of the very theorem it proves
(directly, or through a technical lemma deep in the library). For each
theorem we list the Mathlib statements that imply it trivially, and report
for every proof whether its dependency closure contains one of them, and
the shortest dependency chain to it.

The list of library equivalents (KEY) was compiled by hand. Automating it,
e.g. by trying to close the claim from each library constant with a short
tactic call, is future work.
"""
import json
import os
from collections import deque

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KEY = {
    "primes": ["Nat.exists_infinite_primes", "Nat.infinite_setOf_prime", "Nat.not_bddAbove_setOf_prime"],
    "sqrt2": ["irrational_sqrt_two", "Nat.Prime.irrational_sqrt", "irrational_nrt_of_notint_nrt"],
    "gauss": ["Finset.sum_range_id_mul_two", "Finset.sum_range_id"],
}


def main():
    d = json.load(open(os.path.join(ROOT, "export", "proofs.json"), encoding="utf-8"))
    names = [n["name"] for n in d["nodes"]]
    idx = {n: i for i, n in enumerate(names)}
    deps = [n["deps"] for n in d["nodes"]]
    rows, out = [], {}
    for p in d["proofs"]:
        if p["role"] == "alpha":
            continue
        targets = {idx[k] for k in KEY[p["theorem"]] if k in idx}
        roots = [idx[c["name"]] for c in p["consts"] if c["name"] in idx]
        prev = {r: None for r in roots}
        dq, hit = deque(roots), None
        while dq:
            u = dq.popleft()
            if u in targets:
                hit = u
                break
            for v in deps[u]:
                if v not in prev:
                    prev[v] = u
                    dq.append(v)
        chain = []
        u = hit
        while u is not None:
            chain.append(names[u])
            u = prev[u]
        chain.reverse()                       # proof's direct constant -> ... -> library equivalent
        out[f"{p['theorem']}/{p['label']}"] = chain
        rows.append((p["theorem"], p["label"], p["role"], chain))
    json.dump(out, open(os.path.join(ROOT, "results", "lean_independence.json"), "w"), indent=1)
    tex = lambda s: s.replace("_", r"\_").replace("'", "$'$") if s else s
    with open(os.path.join(ROOT, "results", "lean_independence.tex"), "w") as f:
        f.write("\\begin{tabular}{llllc}\n\\toprule\nTheorem & Proof & role & library equivalent in closure & chain length\\\\\n\\midrule\n")
        for t, l, r, ch in rows:
            lab = l.replace("'", "$'$").replace("+", "$^{+}$")
            if ch:
                f.write(f"{t} & {lab} & {r} & \\texttt{{{tex(ch[-1])}}} & {len(ch) - 1}\\\\\n")
            else:
                f.write(f"{t} & {lab} & {r} & -- & --\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")
    for t, l, r, ch in rows:
        print(f"{t:7s} {l:3s} {r:10s}", " -> ".join(ch) if ch else "independent")


if __name__ == "__main__":
    main()
