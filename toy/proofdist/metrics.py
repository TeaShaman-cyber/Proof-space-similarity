"""
metrics.py -- proof profiles and the dissimilarity metrics (groups 1-6).

Every metric maps two Profiles to a distance d in [0,1] (math.inf is allowed
for "not connected" and is mapped to 1 in the similarity table).
Similarity is reported as s = 1 - d.
"""
from __future__ import annotations
import math
import zlib
from collections import deque
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Dict, List, Callable

from .logic import (check, normalize, key, serialize, proof_tree, tree_size,
                    rule_profile, const_names, term_symbols_in_proof, f_symbols,
                    all_reducts, Lam, Unpack, Var, Fst, Snd, _children)
from .library import LIBRARY, transitive_deps, strength
from .semantics import run, test_sets
from .proofs import CLAIM

# ====================================================================== profile
@dataclass
class Profile:
    name: str
    term: object
    text: str
    nf: object = None
    nf_steps: int = 0
    lemmas: List[str] = field(default_factory=list)
    links: frozenset = frozenset()
    hyps: frozenset = frozenset()
    signature: frozenset = frozenset()
    dep_nodes: frozenset = frozenset()
    dep_edges: frozenset = frozenset()
    strength: int = 0
    msc: Dict[str, float] = field(default_factory=dict)
    witnesses: Dict = field(default_factory=dict)
    traces: Dict = field(default_factory=dict)
    reducts: Dict[str, int] = field(default_factory=dict)
    reducts_complete: bool = True


HYP_NAMES = {("fst",): "Fin", ("snd", "fst"): "AllPrime", ("snd", "snd"): "Cover"}
TEST_SETS = list(test_sets(10))
REDUCT_CAP = 20000


def _hyp_usage(nf) -> frozenset:
    """which components of the hypothesis  Fin ∧ (AllPrime ∧ Cover)  are used"""
    assert isinstance(nf, Lam) and isinstance(nf.body, Unpack)
    h = nf.body.h
    used = set()

    def chain(M):
        path = []
        while isinstance(M, (Fst, Snd)):
            path.append("fst" if isinstance(M, Fst) else "snd")
            M = M.m
        return M, tuple(reversed(path))

    def go(M):
        if isinstance(M, (Fst, Snd)):
            base, path = chain(M)
            if isinstance(base, Var) and base.h == h:
                for k, nm in HYP_NAMES.items():
                    if path[:len(k)] == k:
                        used.add(nm)
                return
        if isinstance(M, Var) and M.h == h:
            used.update(HYP_NAMES.values())
            return
        for _, ch in _children(M):
            go(ch)
    go(nf.body.body)
    return frozenset(used)


def _links(checker) -> frozenset:
    """flow-graph linking: (goal atom position, lemma, lemma atom position)"""
    uf = checker.uf
    out = set()
    for cls in uf.classes():
        labels = [uf.label[t] for t in cls]
        goals = [l[1] for l in labels if l[0] == "goal"]
        lemmas = {(l[1], l[2]) for l in labels if l[0] == "lemma"}
        for g in goals:
            for (nm, pth) in lemmas:
                out.add((g, nm, pth))
    return frozenset(out)


def _msc_dist(lemmas) -> Dict[str, float]:
    dist: Dict[str, float] = {}
    ls = sorted(set(lemmas))
    for l in ls:
        codes = LIBRARY[l].msc
        for c in codes:
            dist[c] = dist.get(c, 0) + 1 / (len(ls) * len(codes))
    return dist


def _explore_reducts(M, cap=REDUCT_CAP):
    """BFS over one-step reducts; returns ({alpha-key: distance}, complete?)"""
    dist = {key(M): 0}
    q = deque([(M, 0)])
    while q:
        T, d = q.popleft()
        for R in all_reducts(T):
            k = key(R)
            if k not in dist:
                dist[k] = d + 1
                if len(dist) > cap:
                    return dist, False
                q.append((R, d + 1))
    return dist, True


def make_profile(name, term, text) -> Profile:
    P = Profile(name, term, text)
    check(term, CLAIM, LIBRARY)
    P.nf, P.nf_steps, _ = normalize(term)
    chk = check(P.nf, CLAIM, LIBRARY)
    P.lemmas = const_names(P.nf)
    P.links = _links(chk)
    P.hyps = _hyp_usage(P.nf)
    sig = set(term_symbols_in_proof(P.nf))
    for l in set(P.lemmas):
        sig |= f_symbols(LIBRARY[l].formula)
    P.signature = frozenset(sig)
    nodes, edges = transitive_deps(set(P.lemmas))
    P.dep_nodes, P.dep_edges = frozenset(nodes), frozenset(edges)
    P.strength = strength(set(P.lemmas))
    P.msc = _msc_dist(P.lemmas)
    for S in TEST_SETS:
        w, tr = run(term, S)
        P.witnesses[S] = w
        P.traces[S] = tuple(tr)
    P.reducts, P.reducts_complete = _explore_reducts(term)
    return P


# ====================================================================== helpers
def jaccard_d(A, B) -> float:
    A, B = set(A), set(B)
    if not A and not B:
        return 0.0
    return 1 - len(A & B) / len(A | B)


def weighted_jaccard_d(a: Dict, b: Dict) -> float:
    ks = set(a) | set(b)
    mx = sum(max(a.get(k, 0), b.get(k, 0)) for k in ks)
    mn = sum(min(a.get(k, 0), b.get(k, 0)) for k in ks)
    return 0.0 if mx == 0 else 1 - mn / mx


def levenshtein(s, t) -> int:
    prev = list(range(len(t) + 1))
    for i, x in enumerate(s, 1):
        cur = [i]
        for j, y in enumerate(t, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (x != y)))
        prev = cur
    return prev[-1]


# ---- Zhang-Shasha tree edit distance (unit costs)
def _postorder(T):
    labels, lmd = [], []

    def go(node):
        lab, ch = node
        first = None
        for c in ch:
            l = go(c)
            if first is None:
                first = l
        idx = len(labels)
        labels.append(lab)
        lmd.append(first if first is not None else idx)
        return lmd[idx]
    go(T)
    return labels, lmd


def tree_edit_distance(A, B) -> int:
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
                for y in range(1, n):
                    ix, jy = li + x - 1, lj + y - 1
                    if lA[ix] == li and lB[jy] == lj:
                        fd[x][y] = min(fd[x - 1][y] + 1, fd[x][y - 1] + 1,
                                       fd[x - 1][y - 1] + (la[ix] != lb[jy]))
                        td[ix][jy] = fd[x][y]
                    else:
                        fd[x][y] = min(fd[x - 1][y] + 1, fd[x][y - 1] + 1,
                                       fd[lA[ix] - li][lB[jy] - lj] + td[ix][jy])
    return td[na - 1][nb - 1]


def ted_norm(TA, TB) -> float:
    return tree_edit_distance(TA, TB) / (tree_size(TA) + tree_size(TB))


def C(s: bytes) -> int:
    return len(zlib.compress(s, 9))


def ncd(x: str, y: str) -> float:
    bx, by = x.encode(), y.encode()
    cx, cy, cxy = C(bx), C(by), C(bx + by)
    return (cxy - min(cx, cy)) / max(cx, cy)


MSC_W = [1.0, 0.5, 0.25]   # edge weights: root-2digit, 2digit-letter, letter-full


def msc_emd(a: Dict[str, float], b: Dict[str, float]) -> float:
    """earth mover's distance on the MSC tree (closed form for tree metrics)"""
    def prefixes(c):
        return [c[:2], c[:3], c]
    mass = {}
    for dist, sgn in ((a, 1), (b, -1)):
        for c, w in dist.items():
            for lvl, pre in enumerate(prefixes(c)):
                mass[(lvl, pre)] = mass.get((lvl, pre), 0) + sgn * w
    emd = sum(MSC_W[lvl] * abs(m) for (lvl, _), m in mass.items())
    return emd / (2 * sum(MSC_W))


# ====================================================================== metrics
def m_raw_ted(A, B):
    return ted_norm(proof_tree(A.term), proof_tree(B.term))


def m_alpha_ted(A, B):
    from .logic import canonical
    return ted_norm(proof_tree(canonical(A.term)), proof_tree(canonical(B.term)))


def m_nf_ted(A, B):
    from .logic import canonical
    return ted_norm(proof_tree(canonical(A.nf)), proof_tree(canonical(B.nf)))


def m_rule_profile(A, B):
    return weighted_jaccard_d(rule_profile(A.nf), rule_profile(B.nf))


def m_flow(A, B):
    return jaccard_d(A.links, B.links)


def m_hyp(A, B):
    return jaccard_d(A.hyps, B.hyps)


def m_signature(A, B):
    return jaccard_d(A.signature, B.signature)


def m_dep_jaccard(A, B):
    return jaccard_d(A.dep_nodes, B.dep_nodes)


def m_dep_ged(A, B):
    num = len(A.dep_nodes ^ B.dep_nodes) + len(A.dep_edges ^ B.dep_edges)
    den = len(A.dep_nodes) + len(B.dep_nodes) + len(A.dep_edges) + len(B.dep_edges)
    return num / den


def m_strength(A, B):
    return abs(A.strength - B.strength) / 6


def m_msc(A, B):
    return msc_emd(A.msc, B.msc)


def m_size(A, B):
    sa, sb = tree_size(proof_tree(A.nf)), tree_size(proof_tree(B.nf))
    return 1 - min(sa, sb) / max(sa, sb)


def m_witness(A, B):
    return sum(A.witnesses[S] != B.witnesses[S] for S in TEST_SETS) / len(TEST_SETS)


def m_trace(A, B):
    tot = 0.0
    for S in TEST_SETS:
        a, b = A.traces[S], B.traces[S]
        tot += levenshtein(a, b) / max(len(a), len(b))
    return tot / len(TEST_SETS)


def m_magnitude(A, B):
    tot = 0.0
    for S in TEST_SETS:
        a, b = math.log(A.witnesses[S]), math.log(B.witnesses[S])
        tot += abs(a - b) / max(a, b)
    return tot / len(TEST_SETS)


def m_ncd_term(A, B):
    return ncd(serialize(A.nf), serialize(B.nf))


def m_ncd_text(A, B):
    return ncd(A.text, B.text)


def two_cell_length(A, B):
    common = set(A.reducts) & set(B.reducts)
    if not common:
        return math.inf
    return min(A.reducts[k] + B.reducts[k] for k in common)


def m_two_cell(A, B):
    L = two_cell_length(A, B)
    return 1.0 if L == math.inf else L / (1 + L)


# ---- identification-level ultrametric (needs a universe of proofs)
LEVELS = ["α-equivalence", "convertibility (2-cell)",
          "same flow-linking (generality)", "same Herbrand content",
          "same conclusion (propositional truncation)"]
TOP = len(LEVELS) - 1


def _related(level, A, B):
    if level == 0:
        return key(A.term) == key(B.term)
    if level == 1:
        return key(A.nf) == key(B.nf)
    if level == 2:
        return A.links == B.links
    if level == 3:
        return all(A.witnesses[S] == B.witnesses[S] for S in TEST_SETS)
    return True


class IdentificationLevel:
    """d(A,B) = (least k s.t. A,B are equivalent under the equivalence
    relation generated by R_0 ∪ ... ∪ R_k on the universe) / TOP"""

    def __init__(self, universe: List[Profile]):
        self.U = universe

    def level(self, A, B):
        U = list(self.U)
        for P in (A, B):
            if all(P is not Q for Q in U):
                U.append(P)
        idx = {id(P): i for i, P in enumerate(U)}
        for k in range(TOP + 1):
            parent = list(range(len(U)))

            def find(i):
                while parent[i] != i:
                    i = parent[i]
                return i
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    if any(_related(l, U[i], U[j]) for l in range(k + 1)):
                        parent[find(i)] = find(j)
            if find(idx[id(A)]) == find(idx[id(B)]):
                return k
        return TOP

    def __call__(self, A, B):
        return self.level(A, B) / TOP


# ====================================================================== registry
@dataclass
class Metric:
    name: str
    group: str
    fn: Callable
    short: str = ""

    @property
    def label(self):
        return f"{self.name} ({self.group})"


def registry(universe=None) -> List[Metric]:
    ms = [
        Metric("Raw TED", "Syntactic", m_raw_ted),
        Metric("α-TED", "Syntactic", m_alpha_ted),
        Metric("NF-TED", "Syntactic", m_nf_ted),
        Metric("Rule-profile", "Syntactic", m_rule_profile),
        Metric("Flow-linking", "Structural", m_flow),
        Metric("Hypothesis-usage", "Structural", m_hyp),
        Metric("Signature", "Structural", m_signature),
        Metric("Dependency-Jaccard", "Dependency & Resource", m_dep_jaccard),
        Metric("Dependency-GED", "Dependency & Resource", m_dep_ged),
        Metric("Axiomatic-strength", "Dependency & Resource", m_strength),
        Metric("MSC-EMD", "Dependency & Resource", m_msc),
        Metric("Size-ratio", "Dependency & Resource", m_size),
        Metric("Herbrand-witness", "Semantic", m_witness),
        Metric("Query-trace", "Semantic", m_trace),
        Metric("Witness-magnitude", "Semantic", m_magnitude),
        Metric("NCD-term", "Information-theoretic", m_ncd_term),
        Metric("NCD-text", "Information-theoretic", m_ncd_text),
        Metric("Shortest 2-cell", "Higher-categorical", m_two_cell),
    ]
    if universe is not None:
        ms.append(Metric("Identification-level", "Higher-categorical",
                         IdentificationLevel(universe)))
    return ms
