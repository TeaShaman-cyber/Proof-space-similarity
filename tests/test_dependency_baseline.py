"""Independent baseline checks for Nikolaou's released export (arXiv:2611.31811).

No imports from the author's metric implementation; no fresh Lean extraction.
The frozen input is the public CC BY 4.0 export at c8c2fcf8.
Run: python3 -B -m unittest discover -s tests -v
"""
import csv
import hashlib
import itertools
import json
import unittest
from collections import defaultdict, deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPORT = ROOT / "export/proofs.json"
SHA256 = "b04282abee424ba567f8af3433330df5ac79763a5a297550f89c4759a82f4435"


def reachable(adj, seeds):
    visited = set(seeds)
    queue = deque(visited)
    while queue:
        for v in adj[queue.popleft()] - visited:
            visited.add(v)
            queue.append(v)
    return visited


def similarity(a, b):
    union = a | b
    return Fraction(len(a & b), len(union)) if union else Fraction(1)


class ExportBaseline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(EXPORT.read_bytes())
        cls.nodes = cls.data["nodes"]
        cls.names = {n["name"]: i for i, n in enumerate(cls.nodes)}
        cls.adj = [set(n["deps"]) for n in cls.nodes]
        cls.groups = defaultdict(list)
        for p in cls.data["proofs"]:
            seeds = {cls.names[c["name"]] for c in p["consts"]}
            cls.groups[p["theorem"]].append((p, reachable(cls.adj, seeds)))

    def test_pinned_input_and_inventory(self):
        self.assertEqual(hashlib.sha256(EXPORT.read_bytes()).hexdigest(), SHA256)
        self.assertEqual(len(self.nodes), 19291)
        self.assertEqual(len(self.names), len(self.nodes))
        self.assertTrue(all(0 <= j < len(self.nodes) for a in self.adj for j in a))
        self.assertEqual(sum(len(n["deps"]) for n in self.nodes), 446780)
        self.assertEqual(sum(map(len, self.adj)), 322005)
        self.assertEqual({k: len(v) for k, v in self.groups.items()},
                         {"primes": 8, "sqrt2": 7, "gauss": 7})

    def test_all_closures_from_direct_constants(self):
        for group in self.groups.values():
            for p, actual in group:
                with self.subTest(proof=p["const"]):
                    self.assertEqual(actual, set(p["closure"]))
                    self.assertEqual(len(actual), p["closure_size"])
                    self.assertEqual(len(actual), len(p["closure"]))

    def test_published_base_tables(self):
        count = 0
        for theorem, group in self.groups.items():
            base, base_set = next(a for a in group if a[0]["role"] == "base")
            with (ROOT / "results" / f"lean_similarity_{theorem}.csv").open(
                encoding="utf-8", newline=""
            ) as f:
                rows = list(csv.reader(f))
            labels = rows[0][2:]
            values = next(row[2:] for row in rows if row[0] == "Dependency-Jaccard")
            self.assertEqual(len(labels), len(values))
            expected = dict(zip(labels, values))
            for p, s in group:
                if p["role"] in ("base", "alpha"):
                    continue
                key = f"s({base['label']},{p['label']}) [{p['role']}]"
                self.assertEqual(f"{float(similarity(base_set, s)):.3f}", expected.pop(key))
                count += 1
            self.assertFalse(expected)
        self.assertEqual(count, 16)

    def test_alpha_controls(self):
        count = 0
        for group in self.groups.values():
            base_set = next(s for p, s in group if p["role"] == "base")
            for p, s in group:
                if p["role"] == "alpha":
                    self.assertEqual(s, base_set)
                    count += 1
        self.assertEqual(count, 3)

    def test_pair_population_and_reported_means(self):
        allp = [a for g in self.groups.values() for a in g if a[0]["role"] != "alpha"]
        self.assertEqual(len(allp), 19)
        within, cross = [], []
        for (p, a), (q, b) in itertools.combinations(allp, 2):
            s = similarity(a, b)
            if p["theorem"] == q["theorem"]:
                within.append(s)
            else:
                cross.append((s, f"{p['theorem']}:{p['label']}", f"{q['theorem']}:{q['label']}"))
        ref = json.loads((ROOT / "results/lean_cross_theorem.json").read_text())[
            "Dependency-Jaccard"
        ]
        self.assertEqual(len(within), ref["n_within"])
        self.assertEqual(len(cross), ref["n_cross"])
        self.assertEqual((len(within), len(cross)), (51, 120))
        self.assertAlmostEqual(float(sum(within) / len(within)), ref["within_mean"], places=14)
        self.assertAlmostEqual(float(sum(x[0] for x in cross) / len(cross)), ref["cross_mean"], places=14)
        top = max(x[0] for x in cross)
        self.assertAlmostEqual(float(top), ref["top_cross_sim"], places=14)
        self.assertIn(tuple(ref["top_cross_pair"]), {(a, b) for s, a, b in cross if s == top})


class SyntheticControls(unittest.TestCase):
    def test_cycle_and_unreachable_vertex(self):
        self.assertEqual(reachable([{1}, {0, 2}, set(), set()], {0}), {0, 1, 2})

    def test_empty_and_containment(self):
        self.assertEqual(similarity(set(), set()), 1)
        self.assertEqual(similarity({1}, {1, 2}), Fraction(1, 2))
        self.assertEqual(similarity({1}, {2}), 0)
