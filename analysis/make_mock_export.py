#!/usr/bin/env python3
"""
make_mock_export.py -- SYNTHETIC export with the same schema as export/proofs.json.

For testing the analysis pipeline only (e.g. before Lean/Mathlib is installed).
The numbers it produces mean NOTHING about the real proofs.

    python3 analysis/make_mock_export.py && python3 analysis/lean_study.py \
        --export export/proofs_MOCK.json --out results_MOCK
"""
import json
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
random.seed(0)

REGISTRY = [
    ("primes", "E", "PD.Primes.E", "base"), ("primes", "E'", "PD.Primes.E'", "same"),
    ("primes", "E+", "PD.Primes.Eplus", "finer"), ("primes", "Eα", "PD.Primes.Ealpha", "alpha"),
    ("primes", "M", "PD.Primes.M", "similar"), ("primes", "G", "PD.Primes.G", "similar"),
    ("primes", "F", "PD.Primes.F", "dissimilar"), ("primes", "Eu", "PD.Primes.Eu", "dissimilar"),
    ("sqrt2", "P", "PD.Sqrt2.P", "base"), ("sqrt2", "P'", "PD.Sqrt2.P'", "same"),
    ("sqrt2", "P+", "PD.Sqrt2.Pplus", "finer"), ("sqrt2", "Pα", "PD.Sqrt2.Palpha", "alpha"),
    ("sqrt2", "T", "PD.Sqrt2.T", "similar"), ("sqrt2", "V", "PD.Sqrt2.V", "similar"),
    ("sqrt2", "R", "PD.Sqrt2.R", "dissimilar"),
    ("gauss", "I", "PD.Gauss.I", "base"), ("gauss", "I'", "PD.Gauss.I'", "same"),
    ("gauss", "I+", "PD.Gauss.Iplus", "finer"), ("gauss", "Iα", "PD.Gauss.Ialpha", "alpha"),
    ("gauss", "Gp", "PD.Gauss.Gp", "similar"), ("gauss", "H", "PD.Gauss.H", "dissimilar"),
    ("gauss", "B", "PD.Gauss.B", "dissimilar"),
]

N_NODES = 3000
nodes = []
for k in range(N_NODES):
    area = random.choice(["Mathlib.Data.Nat", "Mathlib.Algebra.Ring", "Mathlib.Topology.Basic",
                          "Mathlib.Analysis.Normed", "Mathlib.NumberTheory.Fermat", "Init.Core"])
    nodes.append({"name": f"X.c{k}", "module": f"{area}.M{k % 7}",
                  "kind": random.choice(["thm", "def", "induct"]),
                  "deps": random.sample(range(k), min(k, random.randint(0, 4)))})


def closure(roots):
    seen, st = set(), list(roots)
    while st:
        u = st.pop()
        if u in seen:
            continue
        seen.add(u)
        st.extend(nodes[u]["deps"])
    return sorted(seen)


def rt(d):
    if d == 0 or random.random() < 0.3:
        return random.choice(["b0", "b1", "c:X.c1", "c:X.c2", "n1"])
    return "(" + random.choice(["lam", "c:X.c3", "c:X.c4", "app"]) + " " + \
        " ".join(rt(d - 1) for _ in range(random.randint(1, 3))) + ")"


proofs = []
base_tree = {}
for thm, lab, const, role in REGISTRY:
    if role in ("base", "alpha"):
        base_tree.setdefault(thm, rt(7))
        raw = nf = base_tree[thm]
        steps = 3
    elif role == "same":
        nf = base_tree[thm]
        raw = f"(let {rt(3)} {nf})"
        steps = 7
    elif role == "finer":
        nf = raw = f"(app {base_tree[thm]} {rt(3)})"
        steps = 4
    elif role == "similar":
        nf = raw = f"(app {base_tree[thm][:len(base_tree[thm]) // 2]} {rt(6)})".replace("((", "(")
        nf = raw = f"(app {rt(6)} {rt(4)})"
        steps = 2
    else:
        nf = raw = rt(8)
        steps = 2
    roots = random.sample(range(N_NODES // 2, N_NODES), 8) if role not in ("base", "alpha", "same", "finer") \
        else list(range(N_NODES - 8, N_NODES))
    cl = closure(roots)
    consts = [{"name": nodes[r]["name"], "kind": nodes[r]["kind"], "module": nodes[r]["module"],
               "is_class": r % 5 == 0} for r in roots]
    proofs.append({"theorem": thm, "label": lab, "const": const, "role": role, "type": "Claim",
                   "raw": raw, "nf": nf, "steps": steps, "truncated": False, "consts": consts,
                   "axioms": ["propext", "Classical.choice", "Quot.sound"] if role != "same" else ["propext"],
                   "binder_heads": random.choices(["Nat", "Finset", "Eq", "Set"], k=5),
                   "closure_size": len(cl), "closure": cl})

irr = []
for a in REGISTRY:
    for b in REGISTRY:
        if a[0] == b[0] and a[1] < b[1]:
            irr.append({"theorem": a[0], "a": a[1], "b": b[1], "defeq": True})

out = {"mathlib_note": "MOCK DATA -- not real proofs", "proofs": proofs, "nodes": nodes,
       "proof_irrelevance": irr}
os.makedirs(os.path.join(ROOT, "export"), exist_ok=True)
json.dump(out, open(os.path.join(ROOT, "export", "proofs_MOCK.json"), "w"), ensure_ascii=False)
print("wrote export/proofs_MOCK.json (synthetic, for pipeline testing only)")
