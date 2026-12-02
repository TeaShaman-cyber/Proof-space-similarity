"""Fresh export comparison must be name-keyed, not position-keyed."""
import copy
import importlib.util
import unittest
from pathlib import Path

path = Path(__file__).resolve().parents[1] / "research/compare_export.py"
spec = importlib.util.spec_from_file_location("compare_export", path)
compare_export = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compare_export)


def tiny_export():
    return {
        "mathlib_note": "pinned",
        "nodes": [
            {"name": "a", "module": "A", "kind": "thm", "deps": [1, 1]},
            {"name": "B.a", "module": "B", "kind": "thm", "deps": []},
        ],
        "proofs": [{
            "const": "PD.P", "theorem": "t", "label": "P", "role": "base",
            "type": "True", "raw": "c:a", "nf": "c:a", "steps": 0,
            "truncated": False, "consts": [
                {"name": "a", "kind": "thm", "module": "A", "is_class": False}
            ], "axioms": [], "binder_heads": [], "closure": [0, 1], "closure_size": 2,
        }],
        "proof_irrelevance": [],
    }


class ExportComparison(unittest.TestCase):
    def test_permutation_of_node_indices_is_not_graph_drift(self):
        old = tiny_export()
        new = copy.deepcopy(old)
        new["nodes"].reverse()
        new["nodes"][1]["deps"] = [0, 0]
        new["proofs"][0]["closure"] = [1, 0]
        self.assertEqual(compare_export.compare(old, new)["status"], "PASS")

    def test_edge_multiplicity_drift_is_not_hidden_by_set_equality(self):
        old = tiny_export()
        new = copy.deepcopy(old)
        new["nodes"][0]["deps"] = [1]
        r = compare_export.compare(old, new)
        self.assertEqual(r["status"], "DIFFERENT")
        self.assertTrue(r["distinct_edges_equal"])
        self.assertFalse(r["edge_multiset_equal"])

    def test_invalid_export_is_rejected_not_scored(self):
        for changed in ("negative", "duplicate_name", "wrong_closure", "duplicate_closure", "duplicate_proof"):
            p = tiny_export()
            if changed == "negative":
                p["nodes"][0]["deps"] = [-1]
            elif changed == "duplicate_name":
                p["nodes"][1]["name"] = "a"
            elif changed == "wrong_closure":
                p["nodes"][0]["deps"] = []
            elif changed == "duplicate_closure":
                p["proofs"][0]["closure"] = [0, 0]
            else:
                p["proofs"].append(copy.deepcopy(p["proofs"][0]))
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                compare_export.canonical(p)

    def test_proof_normalization_truncation_change_is_reported(self):
        old = tiny_export()
        new = copy.deepcopy(old)
        new["proofs"][0]["truncated"] = True
        r = compare_export.compare(old, new)
        self.assertEqual(r["status"], "DIFFERENT")
        self.assertEqual(r["proof_differences"], {"PD.P": ["truncated"]})

    def test_missing_node_name_is_not_conflated_with_short_suffix(self):
        old = tiny_export()
        new = copy.deepcopy(old)
        new["nodes"][1]["name"] = "C.a"
        r = compare_export.compare(old, new)
        self.assertEqual(r["status"], "DIFFERENT")
        self.assertFalse(r["node_inventory_equal"])
        self.assertFalse(r["distinct_edges_equal"])
