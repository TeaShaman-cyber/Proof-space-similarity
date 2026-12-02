"""Compare released and fresh Nikolaou exports by exact Lean name.

Combined dependency edges are untyped here. Equality of this representation
does not certify full proof independence or mathematical equivalence.
"""
import argparse
import hashlib
import itertools
import json
from collections import Counter, deque
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(data):
    require(set(data) == {"mathlib_note", "nodes", "proofs", "proof_irrelevance"},
            "unexpected export fields")
    nodes = data["nodes"]
    names = [n["name"] for n in nodes]
    require(all(isinstance(n, str) and n for n in names)
            and len(names) == len(set(names)), "duplicate or invalid node name")

    def name_at(index):
        require(type(index) is int and 0 <= index < len(names), "invalid node index")
        return names[index]

    inventory = {}
    adj = {}
    edges = Counter()
    for node in nodes:
        require(set(node) == {"name", "module", "kind", "deps"}, "unexpected node fields")
        name = node["name"]
        inventory[name] = (node["module"], node["kind"])
        deps = [name_at(i) for i in node["deps"]]
        adj[name] = set(deps)
        edges.update((name, d) for d in deps)

    proofs = {}
    labels = {}
    covered = set()
    for p in data["proofs"]:
        require(set(p) == {"const", "theorem", "label", "role", "type", "raw", "nf",
                           "steps", "truncated", "consts", "axioms", "binder_heads",
                           "closure", "closure_size"}, "unexpected proof fields")
        key = p["const"]
        label = (p["theorem"], p["label"])
        require(key not in proofs and label not in labels, "duplicate proof identity")
        labels[label] = key
        require(type(p["truncated"]) is bool and type(p["steps"]) is int
                and p["steps"] >= 0, "invalid normalization metadata")
        seeds = {}
        for seed in p["consts"]:
            require(set(seed) == {"name", "module", "kind", "is_class"},
                    "unexpected seed fields")
            name = seed["name"]
            require(name not in seeds and name in inventory
                    and inventory[name] == (seed["module"], seed["kind"])
                    and type(seed["is_class"]) is bool, "invalid or duplicate seed")
            seeds[name] = seed
        closure = [name_at(i) for i in p["closure"]]
        require(type(p["closure_size"]) is int
                and p["closure_size"] == len(closure) == len(set(closure)),
                "invalid closure inventory")
        reached = set(seeds)
        queue = deque(seeds)
        while queue:
            new = adj[queue.popleft()] - reached
            reached.update(new)
            queue.extend(new)
        require(reached == set(closure), f"closure mismatch: {key}")
        covered.update(reached)
        # Preserve sequence-sensitive term/binder fields; normalize only sets
        # and index-keyed fields. Edge occurrence counts remain separate.
        proofs[key] = {**p, "closure": sorted(reached),
                       "consts": [seeds[n] for n in sorted(seeds)],
                       "axioms": sorted(p["axioms"])}
    require(covered == set(names), "node inventory is not union of closures")
    irrelevance = {}
    for row in data["proof_irrelevance"]:
        require(set(row) == {"theorem", "a", "b", "defeq"}, "unexpected pair fields")
        theorem, a, b = row["theorem"], row["a"], row["b"]
        pair = (theorem, *sorted((a, b)))
        require(a != b and (theorem, a) in labels and (theorem, b) in labels
                and pair not in irrelevance and type(row["defeq"]) is bool,
                "invalid or duplicate proof-irrelevance pair")
        irrelevance[pair] = row["defeq"]
    expected_pairs = {(t, a, b) for t in {t for t, _ in labels}
                      for a, b in itertools.combinations(sorted(x for s, x in labels if s == t), 2)}
    require(set(irrelevance) == expected_pairs, "incomplete proof-irrelevance pairs")
    return {"note": data["mathlib_note"], "nodes": inventory, "edges": edges,
            "proofs": proofs, "irrelevance": irrelevance}


def counts(value):
    return {"nodes": len(value["nodes"]), "edge_entries": sum(value["edges"].values()),
            "distinct_edges": len(value["edges"]), "proofs": len(value["proofs"]),
            "proof_irrelevance_pairs": len(value["irrelevance"]),
            "truncated": sorted(k for k, p in value["proofs"].items() if p["truncated"])}


def compare(old, new):
    a, b = canonical(old), canonical(new)
    differences = {}
    for key in sorted(a["proofs"].keys() | b["proofs"].keys()):
        if key not in a["proofs"] or key not in b["proofs"]:
            differences[key] = ["missing proof"]
        else:
            p, q = a["proofs"][key], b["proofs"][key]
            fields = sorted(k for k in p if p[k] != q[k])
            if fields:
                differences[key] = fields
    result = {
        "schema": "theseus.nikolaou-export-comparison.v1",
        "released": counts(a), "fresh": counts(b),
        "node_inventory_equal": a["nodes"] == b["nodes"],
        "distinct_edges_equal": set(a["edges"]) == set(b["edges"]),
        "edge_multiset_equal": a["edges"] == b["edges"],
        "missing_edge_entries": sum((a["edges"] - b["edges"]).values()),
        "extra_edge_entries": sum((b["edges"] - a["edges"]).values()),
        "proof_differences": differences,
        "proof_irrelevance_equal": a["irrelevance"] == b["irrelevance"],
        "mathlib_note_equal": a["note"] == b["note"],
    }
    result["status"] = "PASS" if a == b else "DIFFERENT"
    return result


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--released", type=Path, required=True)
    parser.add_argument("--fresh", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    old, new = args.released.read_bytes(), args.fresh.read_bytes()
    receipt = compare(json.loads(old, object_pairs_hook=unique_object),
                      json.loads(new, object_pairs_hook=unique_object))
    receipt.update(released_sha256=hashlib.sha256(old).hexdigest(),
                   fresh_sha256=hashlib.sha256(new).hexdigest(), bytes_equal=old == new)
    args.out.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))
    return 0 if receipt["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
