#!/usr/bin/env python3
"""
lean_study.py -- proof-dissimilarity metrics on Lean 4 / Mathlib proofs.

Input : export/proofs.json   (written by `lake env lean ProofDist/RunExport.lean`)
        ProofDist/*.lean      (source text, delimited by `-- @proof` / `-- @end`)
Output: results/  CSV, LaTeX and JSON tables used by the manuscript.

    python3 analysis/lean_study.py [--export export/proofs.json] [--out results] [--exact-ted]

Standard library only (Python >= 3.9).
"""
from __future__ import annotations
import argparse
import csv
import itertools
import json
import math
import os
import re
import statistics
import sys
import zlib
from collections import Counter
from dataclasses import dataclass, field
from typing import Dict, List

sys.setrecursionlimit(1_000_000)
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ======================================================================= parsing
def parse_sexpr(s: str):
    """'(lab a (lab2 b) c)' -> (label, [children]); atoms -> (atom, []).  Iterative."""
    toks = re.findall(r"\(|\)|[^\s()]+", s)
    stack = []          # frames: [label, children]
    root = None
    i = 0
    while i < len(toks):
        t = toks[i]
        if t == "(":
            stack.append([toks[i + 1], []])
            i += 2
            continue
        if t == ")":
            lab, ch = stack.pop()
            node = (lab, ch)
        else:
            node = (t, [])
        if stack:
            stack[-1][1].append(node)
        else:
            root = node
        i += 1
    return root


def tree_size(T) -> int:
    n, stack = 0, [T]
    while stack:
        lab, ch = stack.pop()
        n += 1
        stack.extend(ch)
    return n


def labels(T):
    stack = [T]
    while stack:
        lab, ch = stack.pop()
        yield lab
        stack.extend(ch)


def read_sources(src_dir: str) -> Dict[str, str]:
    """map 'theorem/short' -> source text of the block (comments stripped)"""
    out = {}
    for fn in sorted(os.listdir(src_dir)):
        if not fn.endswith(".lean"):
            continue
        txt = open(os.path.join(src_dir, fn), encoding="utf-8").read()
        for m in re.finditer(r"-- @proof (\S+)\n(.*?)-- @end", txt, re.S):
            out[m.group(1)] = strip_comments(m.group(2))
    return out


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return "\n".join(l.rstrip() for l in s.splitlines() if l.strip())


def tokens(s: str) -> List[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_'.!?₀-₉]*|\d+|\S", s)


# ======================================================================= profile
THEOREM_KEY = {"primes": "primes", "sqrt2": "sqrt2", "gauss": "gauss"}


@dataclass
class Proof:
    theorem: str
    label: str
    const: str
    role: str
    raw_s: str
    nf_s: str
    steps: int
    truncated: bool
    consts: List[dict]
    axioms: List[str]
    binder_heads: List[str]
    closure: frozenset
    source: str
    raw: tuple = None
    nf: tuple = None
    kinds: Dict[str, str] = field(default_factory=dict)

    @property
    def short(self):
        return self.const.split(".")[-1]


def load(export_path: str, src_dir: str):
    data = json.load(open(export_path, encoding="utf-8"))
    sources = read_sources(src_dir)
    proofs = []
    for p in data["proofs"]:
        short = p["const"].split(".")[-1]
        src = sources.get(f"{p['theorem']}/{short}", "")
        pr = Proof(p["theorem"], p["label"], p["const"], p["role"], p["raw"], p["nf"],
                   p["steps"], p["truncated"], p["consts"], p["axioms"],
                   p["binder_heads"], frozenset(p["closure"]), src)
        # Lean names auto-generated auxiliary lemmas after their parent theorem
        # (e.g. PD.Primes.Ealpha._proof_1_1); canonicalise so that alpha-variants agree.
        pr.raw_s = pr.raw_s.replace("c:" + p["const"] + ".", "c:SELF.")
        pr.raw = parse_sexpr(pr.raw_s)
        pr.nf = parse_sexpr(pr.nf_s)
        pr.kinds = {sanitize(c["name"]): c["kind"] for c in pr.consts}
        proofs.append(pr)
    nodes = data["nodes"]
    outdeg = [len(n["deps"]) for n in nodes]
    irr = {(r["theorem"], r["a"], r["b"]): r["defeq"] for r in data.get("proof_irrelevance", [])}
    return proofs, nodes, outdeg, irr


def sanitize(s: str) -> str:
    return "".join("_" if c in " ()\n" else c for c in s)


# ======================================================================= distances
def jaccard_d(A, B) -> float:
    A, B = set(A), set(B)
    if not A and not B:
        return 0.0
    return 1 - len(A & B) / len(A | B)


def wjaccard_d(a: Counter, b: Counter) -> float:
    ks = set(a) | set(b)
    mx = sum(max(a[k], b[k]) for k in ks)
    mn = sum(min(a[k], b[k]) for k in ks)
    return 0.0 if mx == 0 else 1 - mn / mx


def levenshtein(s, t) -> int:
    if len(s) < len(t):
        s, t = t, s
    prev = list(range(len(t) + 1))
    for i, x in enumerate(s, 1):
        cur = [i]
        for j, y in enumerate(t, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (x != y)))
        prev = cur
    return prev[-1]


# ---- Zhang-Shasha tree edit distance (unit costs), iterative post-order
def _postorder(T):
    """post-order labels and leftmost-leaf-descendant indices (iterative)"""
    labs, lmd = [], []
    stack = [(T, 0, None)]          # (node, next child index, leftmost of first child)
    firsts = []
    while stack:
        node, k, first = stack.pop()
        if k < len(node[1]):
            stack.append((node, k + 1, first))
            stack.append((node[1][k], 0, None))
            firsts.append(None)     # placeholder to receive child's lmd
            continue
        idx = len(labs)
        labs.append(node[0])
        l = first if first is not None else idx
        lmd.append(l)
        # report to parent
        if stack:
            pnode, pk, pfirst = stack.pop()
            firsts.pop()
            if pfirst is None:
                pfirst = l
            stack.append((pnode, pk, pfirst))
    return labs, lmd


def zhang_shasha(A, B) -> int:
    la, lA = _postorder(A)
    lb, lB = _postorder(B)
    na, nb = len(la), len(lb)

    def keyroots(lmd, n):
        seen, kr = set(), []
        for i in range(n - 1, -1, -1):
            if lmd[i] not in seen:
                seen.add(lmd[i])
                kr.append(i)
        return sorted(kr)

    td = [[0] * nb for _ in range(na)]
    for i in keyroots(lA, na):
        for j in keyroots(lB, nb):
            li, lj = lA[i], lB[j]
            m, n = i - li + 2, j - lj + 2
            fd = [[0] * n for _ in range(m)]
            for x in range(1, m):
                fd[x][0] = fd[x - 1][0] + 1
            for y in range(1, n):
                fd[0][y] = fd[0][y - 1] + 1
            for x in range(1, m):
                ix = li + x - 1
                for y in range(1, n):
                    jy = lj + y - 1
                    if lA[ix] == li and lB[jy] == lj:
                        v = min(fd[x - 1][y] + 1, fd[x][y - 1] + 1,
                                fd[x - 1][y - 1] + (la[ix] != lb[jy]))
                        fd[x][y] = v
                        td[ix][jy] = v
                    else:
                        fd[x][y] = min(fd[x - 1][y] + 1, fd[x][y - 1] + 1,
                                       fd[lA[ix] - li][lB[jy] - lj] + td[ix][jy])
    return td[na - 1][nb - 1]


# ---- pq-gram distance (Augsten, Böhlen & Gamper 2005): fast TED approximation
def pq_grams(T, p=2, q=3):
    out = Counter()

    def go(node, anc):
        lab, ch = node
        stem = (anc + (lab,))[-p:]
        stem = ("*",) * (p - len(stem)) + stem
        if not ch:
            out[stem + ("*",) * q] += 1
        else:
            base = ("*",) * (q - 1) + tuple(c[0] for c in ch) + ("*",) * (q - 1)
            for k in range(len(base) - q + 1):
                out[stem + base[k:k + q]] += 1
        for c in ch:
            go(c, stem)
    go(T, ())
    return out


def pq_distance(A, B) -> float:
    a, b = pq_grams(A), pq_grams(B)
    inter = sum((a & b).values())
    tot = sum(a.values()) + sum(b.values())
    return 1 - 2 * inter / tot if tot else 0.0


EXACT_LIMIT = 2_500_000      # max |A|*|B| for exact Zhang-Shasha
APPROX_USED = set()


def ted_norm(A, B, tag="", exact=False) -> float:
    sa, sb = tree_size(A), tree_size(B)
    if exact or sa * sb <= EXACT_LIMIT:
        return zhang_shasha(A, B) / (sa + sb)
    APPROX_USED.add(tag)
    return pq_distance(A, B)


def C(b: bytes) -> int:
    return len(zlib.compress(b, 9))


def ncd(x: str, y: str) -> float:
    bx, by = x.encode(), y.encode()
    cx, cy, cxy = C(bx), C(by), C(bx + by)
    return (cxy - min(cx, cy)) / max(cx, cy)


# ---- module-tree EMD
def module_emd(a: Counter, b: Counter) -> float:
    def norm(c):
        t = sum(c.values())
        return {k: v / t for k, v in c.items()} if t else {}
    pa, pb = norm(a), norm(b)
    if not pa and not pb:
        return 0.0
    depth = max(len(m.split(".")) for m in list(pa) + list(pb))
    w = [2.0 ** -(l) for l in range(depth)]          # edge weight into level l+1
    mass = Counter()
    for dist, sgn in ((pa, 1), (pb, -1)):
        for m, x in dist.items():
            parts = m.split(".")
            for l in range(len(parts)):
                mass[(l, ".".join(parts[:l + 1]))] += sgn * x
    emd = sum(w[l] * abs(v) for (l, _), v in mass.items())
    return emd / (2 * sum(w))


# ======================================================================= metrics
class Ctx:
    def __init__(self, proofs, nodes, outdeg, irr, exact):
        self.proofs, self.nodes, self.outdeg, self.irr = proofs, nodes, outdeg, irr
        self.exact = exact
        self._cache = {}

    def memo(self, key, fn):
        if key not in self._cache:
            self._cache[key] = fn()
        return self._cache[key]


def thm_consts(P):
    return {c["name"] for c in P.consts if c["kind"] == "thm"}


def vocab(P):
    return {c["name"] for c in P.consts if c["kind"] in ("def", "induct", "ctor", "rec", "opaque", "quot")}


def classes(P):
    return {c["name"] for c in P.consts if c["is_class"]}


def modules_of(P, kinds=("thm", "def")):
    return Counter(c["module"] for c in P.consts if c["kind"] in kinds)


def area(module: str, depth=3):
    return ".".join(module.split(".")[:depth])


def rule_profile(P):
    cnt = Counter()
    for lab in labels(P.nf):
        if lab.startswith("c:"):
            cnt["const:" + P.kinds.get(lab[2:], "?")] += 1
        elif lab.startswith("b"):
            cnt["bvar"] += 1
        elif lab.startswith("n"):
            cnt["lit"] += 1
        elif lab.startswith("proj:"):
            cnt["proj"] += 1
        else:
            cnt[lab] += 1
    return cnt


def m_source_edit(ctx, A, B):
    ta, tb = tokens(A.source), tokens(B.source)
    if not ta and not tb:
        return 0.0
    return levenshtein(ta, tb) / max(len(ta), len(tb))


def m_term_ted(ctx, A, B):
    return ctx.memo(("tt", A.const, B.const),
                    lambda: ted_norm(A.raw, B.raw, "Term-TED", ctx.exact))


def m_nf_ted(ctx, A, B):
    return ctx.memo(("nt", A.const, B.const),
                    lambda: ted_norm(A.nf, B.nf, "NF-TED", ctx.exact))


def m_rule(ctx, A, B):
    return wjaccard_d(rule_profile(A), rule_profile(B))


def m_vocab(ctx, A, B):
    return jaccard_d(vocab(A), vocab(B))


def m_classes(ctx, A, B):
    return jaccard_d(classes(A), classes(B))


def m_binders(ctx, A, B):
    return wjaccard_d(Counter(A.binder_heads), Counter(B.binder_heads))


def m_premises(ctx, A, B):
    return jaccard_d(thm_consts(A), thm_consts(B))


def m_dep_jaccard(ctx, A, B):
    return jaccard_d(A.closure, B.closure)


def m_dep_ged(ctx, A, B):
    od = ctx.outdeg
    sym = A.closure ^ B.closure
    num = len(sym) + sum(od[u] for u in sym)
    den = len(A.closure) + len(B.closure) + sum(od[u] for u in A.closure) + sum(od[u] for u in B.closure)
    return num / den if den else 0.0


def m_axioms(ctx, A, B):
    return jaccard_d(A.axioms, B.axioms)


def m_module_emd(ctx, A, B):
    return module_emd(modules_of(A), modules_of(B))


def m_size(ctx, A, B):
    sa, sb = tree_size(A.nf), tree_size(B.nf)
    return 1 - min(sa, sb) / max(sa, sb)


def m_kernel_defeq(ctx, A, B):
    if A is B:
        return 0.0
    k = (A.theorem,) + tuple(sorted([A.label, B.label]))
    ok = ctx.irr.get(k, True)
    return 0.0 if ok else 1.0


def m_ncd_source(ctx, A, B):
    return ncd(A.source, B.source)


def m_ncd_term(ctx, A, B):
    return ncd(A.nf_s, B.nf_s)


def two_cell(A, B):
    if A.raw_s == B.raw_s:
        return 0
    if A.nf_s == B.nf_s:
        return A.steps + B.steps
    return math.inf


def m_two_cell(ctx, A, B):
    L = two_cell(A, B)
    return 1.0 if L == math.inf else L / (1 + L)


LEVELS = ["identical term (α)", "same normal form (2-cell)", "same direct premises",
          "same Mathlib areas", "kernel definitional equality (proof irrelevance)"]


def related(level, A, B, ctx):
    if level == 0:
        return A.raw_s == B.raw_s
    if level == 1:
        return A.nf_s == B.nf_s
    if level == 2:
        return thm_consts(A) == thm_consts(B)
    if level == 3:
        return {area(m) for m in modules_of(A, ("thm",))} == {area(m) for m in modules_of(B, ("thm",))}
    return m_kernel_defeq(ctx, A, B) == 0.0


def id_level(ctx, A, B):
    U = [P for P in ctx.proofs if P.theorem == A.theorem]
    for P in (A, B):
        if all(P is not Q for Q in U):
            U.append(P)
    idx = {id(P): i for i, P in enumerate(U)}
    for k in range(len(LEVELS)):
        parent = list(range(len(U)))

        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for i, j in itertools.combinations(range(len(U)), 2):
            if any(related(l, U[i], U[j], ctx) for l in range(k + 1)):
                parent[find(i)] = find(j)
        if find(idx[id(A)]) == find(idx[id(B)]):
            return k
    return len(LEVELS) - 1


def m_id_level(ctx, A, B):
    return id_level(ctx, A, B) / (len(LEVELS) - 1)


METRICS = [
    ("Source-edit", "Syntactic", m_source_edit),
    ("Term-TED", "Syntactic", m_term_ted),
    ("NF-TED", "Syntactic", m_nf_ted),
    ("Rule-profile", "Syntactic", m_rule),
    ("Vocabulary", "Structural", m_vocab),
    ("Typeclass-footprint", "Structural", m_classes),
    ("Binder-profile", "Structural", m_binders),
    ("Direct-premises", "Dependency & Resource", m_premises),
    ("Dependency-Jaccard", "Dependency & Resource", m_dep_jaccard),
    ("Dependency-GED", "Dependency & Resource", m_dep_ged),
    ("Axiom-profile", "Dependency & Resource", m_axioms),
    ("Module-EMD", "Dependency & Resource", m_module_emd),
    ("Size-ratio", "Dependency & Resource", m_size),
    ("Kernel-defeq", "Semantic", m_kernel_defeq),
    ("NCD-source", "Information-theoretic", m_ncd_source),
    ("NCD-term", "Information-theoretic", m_ncd_term),
    ("Shortest 2-cell", "Higher-categorical", m_two_cell),
    ("Identification-level", "Higher-categorical", m_id_level),
]

# analytic marks (P9 computability, P10 informal applicability)
THEORY = {
    "Source-edit": ("Y", "Y"), "Term-TED": ("P", "N"), "NF-TED": ("P", "N"),
    "Rule-profile": ("P", "N"), "Vocabulary": ("Y", "P"), "Typeclass-footprint": ("Y", "P"),
    "Binder-profile": ("Y", "N"), "Direct-premises": ("Y", "P"), "Dependency-Jaccard": ("Y", "P"),
    "Dependency-GED": ("Y", "P"), "Axiom-profile": ("Y", "N"), "Module-EMD": ("Y", "P"),
    "Size-ratio": ("P", "P"), "Kernel-defeq": ("Y", "N"), "NCD-source": ("Y", "Y"),
    "NCD-term": ("Y", "N"), "Shortest 2-cell": ("P", "N"), "Identification-level": ("P", "N"),
}

PROPS = ["P1", "P2", "P3", "P4", "P5", "P6", "P7", "P8", "P9", "P10"]
PROP_NAMES = {
    "P1": "Reflexivity", "P2": "Symmetry", "P3": "Triangle inequality", "P4": "α-invariance",
    "P5": "Bureaucracy invariance", "P6": "Granularity robustness", "P7": "Discrimination",
    "P8": "Intuitive ordering", "P9": "Effective computability", "P10": "Informal applicability"}
EPS = 1e-9


# ======================================================================= evaluation
def by_theorem(proofs):
    out = {}
    for P in proofs:
        out.setdefault(P.theorem, []).append(P)
    return out


def role(group, r):
    return [P for P in group if P.role == r]


def eval_properties(ctx, fn, group):
    base = role(group, "base")[0]
    same = role(group, "same")[0]
    finer = role(group, "finer")[0]
    alpha = role(group, "alpha")[0]
    sim, dis = role(group, "similar"), role(group, "dissimilar")
    U = [P for P in group if P.role != "alpha"]
    d = lambda a, b: fn(ctx, a, b)
    f = lambda x: 1.0 if x == math.inf else x
    marks = {}
    marks["P1"] = all(abs(d(X, X)) < EPS for X in U)
    marks["P2"] = all(abs(f(d(X, Y)) - f(d(Y, X))) < EPS for X, Y in itertools.combinations(U, 2))
    marks["P3"] = all(d(X, Z) <= d(X, Y) + d(Y, Z) + EPS for X, Y, Z in itertools.permutations(U, 3))
    marks["P4"] = abs(d(base, alpha)) < EPS
    marks["P5"] = d(base, same) <= 0.05
    others = [d(base, X) for X in sim + dis]
    marks["P6"] = d(base, finer) < min(others) - EPS
    marks["P7"] = min(others) > 0.05
    ds_sim = [d(base, X) for X in sim]
    ds_dis = [d(base, X) for X in dis]
    marks["P8"] = (d(base, same) < min(ds_sim) - EPS) and (statistics.mean(ds_sim) < statistics.mean(ds_dis) - EPS)
    return marks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--export", default=os.path.join(ROOT, "export", "proofs.json"))
    ap.add_argument("--src", default=os.path.join(ROOT, "ProofDist"))
    ap.add_argument("--out", default=os.path.join(ROOT, "results"))
    ap.add_argument("--exact-ted", action="store_true")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)

    proofs, nodes, outdeg, irr = load(args.export, args.src)
    ctx = Ctx(proofs, nodes, outdeg, irr, args.exact_ted)
    groups = by_theorem(proofs)
    order = ["primes", "sqrt2", "gauss"]
    groups = {k: groups[k] for k in order if k in groups}

    # ---------------------------------------------------------- facts
    facts = []
    for P in proofs:
        facts.append({
            "theorem": P.theorem, "label": P.label, "role": P.role,
            "raw_size": tree_size(P.raw), "nf_size": tree_size(P.nf), "steps": P.steps,
            "truncated": P.truncated, "premises": len(thm_consts(P)), "closure": len(P.closure),
            "axioms": P.axioms, "source_tokens": len(tokens(P.source))})
    json.dump(facts, open(os.path.join(args.out, "lean_proof_facts.json"), "w"), indent=1, ensure_ascii=False)

    # ---------------------------------------------------------- per-theorem similarity
    per = {}       # (metric, theorem) -> {label: similarity to base}
    for name, grp, fn in METRICS:
        for t, G in groups.items():
            base = role(G, "base")[0]
            per[(name, t)] = {P.label: (0.0 if fn(ctx, base, P) == math.inf else 1 - fn(ctx, base, P))
                              for P in G if P.role not in ("base", "alpha")}

    # ---------------------------------------------------------- pooled table
    rows = []
    for name, grp, fn in METRICS:
        cols = {"same": [], "finer": [], "similar": [], "dissimilar": []}
        full = 0
        top = 0
        for t, G in groups.items():
            sims = per[(name, t)]
            by = {r: [sims[P.label] for P in role(G, r)] for r in cols}
            for r in cols:
                cols[r].append(statistics.mean(by[r]))
            if by["same"][0] > statistics.mean(by["similar"]) > statistics.mean(by["dissimilar"]):
                full += 1
            if by["same"][0] > max(by["similar"] + by["dissimilar"]):
                top += 1
        n = len(groups)
        mark = "Y" if full == n else ("P" if (full > 0 or top == n) else "N")
        rows.append((name, grp, {r: statistics.mean(v) for r, v in cols.items()}, mark, full))

    with open(os.path.join(args.out, "lean_similarity_pooled.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["metric", "group", "same", "similar", "dissimilar", "order", "theorems_in_order", "finer"])
        for name, grp, c, mark, full in rows:
            w.writerow([name, grp] + [f"{c[r]:.3f}" for r in ("same", "similar", "dissimilar")] + [mark, full, f"{c['finer']:.3f}"])

    sym = {"Y": r"\cmark", "N": r"\xmark", "P": r"\pmark"}
    tex = lambda s: s.replace("&", r"\&").replace("α", r"$\alpha$")
    approx = lambda name: r"$^\dagger$" if name in APPROX_USED else ""
    with open(os.path.join(args.out, "lean_similarity_pooled.tex"), "w") as f:
        f.write("\\begin{tabular}{l ccc cc c}\n\\toprule\n")
        f.write(" & \\multicolumn{3}{c}{mean similarity to base} & & & robustness\\\\\n\\cmidrule(lr){2-4}\\cmidrule(lr){7-7}\n")
        f.write("Metric (Group) & same & similar & dissimilar & order & $k/3$ & finer\\\\\n\\midrule\n")
        last = None
        for name, grp, c, mark, full in rows:
            if last and grp != last:
                f.write("\\addlinespace\n")
            last = grp
            f.write(f"{tex(name)}{approx(name)} ({tex(grp)}) & {c['same']:.3f} & {c['similar']:.3f} & "
                    f"{c['dissimilar']:.3f} & {sym[mark]} & {full} & {c['finer']:.3f}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # per-theorem tables
    for t, G in groups.items():
        labs = [P.label for P in G if P.role not in ("base", "alpha")]
        roles = {P.label: P.role for P in G}
        base = role(G, "base")[0].label
        with open(os.path.join(args.out, f"lean_similarity_{t}.csv"), "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["metric", "group"] + [f"s({base},{l}) [{roles[l]}]" for l in labs])
            for name, grp, fn in METRICS:
                w.writerow([name, grp] + [f"{per[(name, t)][l]:.3f}" for l in labs])
        with open(os.path.join(args.out, f"lean_similarity_{t}.tex"), "w") as f:
            f.write("\\begin{tabular}{l" + "c" * len(labs) + "}\n\\toprule\n")
            f.write("Metric & " + " & ".join(f"{tex(l)}" for l in labs) + "\\\\\n")
            f.write(" & " + " & ".join(f"\\emph{{{roles[l]}}}" for l in labs) + "\\\\\n\\midrule\n")
            for name, grp, fn in METRICS:
                f.write(f"{tex(name)} & " + " & ".join(f"{per[(name, t)][l]:.2f}" for l in labs) + "\\\\\n")
            f.write("\\bottomrule\n\\end{tabular}\n")

    # ---------------------------------------------------------- properties
    prop_rows = []
    for name, grp, fn in METRICS:
        per_t = {t: eval_properties(ctx, fn, G) for t, G in groups.items()}
        marks = {}
        for p in PROPS[:8]:
            k = sum(per_t[t][p] for t in groups)
            marks[p] = "Y" if k == len(groups) else ("N" if k == 0 else "P")
        marks["P9"], marks["P10"] = THEORY[name]
        score = sum({"Y": 1, "P": 0.5, "N": 0}[marks[p]] for p in PROPS)
        prop_rows.append((name, grp, marks, score))
    with open(os.path.join(args.out, "lean_properties.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["metric", "group"] + [f"{p} {PROP_NAMES[p]}" for p in PROPS] + ["score"])
        for name, grp, marks, score in prop_rows:
            w.writerow([name, grp] + [marks[p] for p in PROPS] + [score])
    with open(os.path.join(args.out, "lean_properties.tex"), "w") as f:
        f.write("\\begin{tabular}{l" + "c" * len(PROPS) + "c}\n\\toprule\n")
        f.write("Metric (Group) & " + " & ".join(PROPS) + " & score\\\\\n\\midrule\n")
        last = None
        for name, grp, marks, score in prop_rows:
            if last and grp != last:
                f.write("\\addlinespace\n")
            last = grp
            f.write(f"{tex(name)} ({tex(grp)}) & " + " & ".join(sym[marks[p]] for p in PROPS) + f" & {score:g}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ---------------------------------------------------------- facts table
    with open(os.path.join(args.out, "lean_proof_facts.tex"), "w") as f:
        f.write("\\begin{tabular}{llcccccl}\n\\toprule\nTheorem & Proof (role) & tokens & $|M|$ & $|\\mathrm{nf}|$ & premises & closure & axioms\\\\\n\\midrule\n")
        for x in facts:
            if x["role"] == "alpha":
                continue
            ax = ", ".join(a.split(".")[-1] for a in x["axioms"]) or "none"
            f.write(f"{x['theorem']} & {tex(x['label'])} ({x['role']}) & {x['source_tokens']} & {x['raw_size']} & "
                    f"{x['nf_size']}{'*' if x['truncated'] else ''} & {x['premises']} & {x['closure']} & {ax}\\\\\n")
        f.write("\\bottomrule\n\\end{tabular}\n")

    # ---------------------------------------------------------- id levels & summary
    levels = {}
    for t, G in groups.items():
        base = role(G, "base")[0]
        for P in G:
            if P is not base:
                levels[f"{t}:{base.label},{P.label}"] = LEVELS[id_level(ctx, base, P)]
    json.dump({"levels": levels, "ted_approximated": sorted(APPROX_USED)},
              open(os.path.join(args.out, "lean_identification_levels.json"), "w"), indent=1, ensure_ascii=False)

    with open(os.path.join(args.out, "lean_summary.md"), "w", encoding="utf-8") as f:
        f.write("# Lean/Mathlib study — pooled similarity to base (mean over theorems)\n\n")
        f.write("| Metric (Group) | same | similar | dissimilar | order | k/3 | finer |\n|---|---|---|---|---|---|---|\n")
        for name, grp, c, mark, full in rows:
            f.write(f"| {name} ({grp}) | {c['same']:.3f} | {c['similar']:.3f} | {c['dissimilar']:.3f} | {mark} | {full} | {c['finer']:.3f} |\n")
        f.write("\n# Properties\n\n| Metric | " + " | ".join(PROPS) + " | score |\n|---|" + "---|" * (len(PROPS) + 1) + "\n")
        for name, grp, marks, score in prop_rows:
            f.write(f"| {name} | " + " | ".join(marks[p] for p in PROPS) + f" | {score:g} |\n")
        if APPROX_USED:
            f.write(f"\nTED approximated by pq-grams for: {sorted(APPROX_USED)} (use --exact-ted for exact)\n")
    print(open(os.path.join(args.out, "lean_summary.md"), encoding="utf-8").read())


if __name__ == "__main__":
    main()
