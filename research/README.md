# Independent H1 reproduction

Coordination: [Repo Search #263](https://github.com/TeaShaman-cyber/theseus-repo-search-lab/issues/263).

Original source and released data: Nikolaos Nikolaou, *How Far Apart Are
Two Proofs?*, arXiv:2611.31811, nnikolaou/Proof-space-similarity at
c8c2fcf8df475c804a4940b0325832962e6f2737. Code MIT, data CC BY 4.0.
The original Lean proofs, exporter, metric code and published data remain
unchanged.

The baseline tests independently reconstruct dependency closure and published
Jaccard values from the original export. The fresh comparison is a separate
experiment: name-keyed graph inventory, directed edge sets AND multiplicities,
normal-form seeds, independently reconstructed closures, exported proof-term
representations, truncation and proof-irrelevance pairs. It allows numeric node
index permutation and set ordering, not identity or dependency drift. It does
not infer mathematical independence or treat these mixed dependencies as
value-only edges. Furstenberg's released normalization is truncated and remains
explicitly marked as such.

```sh
python3 -B -m unittest discover -s tests -v
python3 -B research/compare_export.py --released export/proofs.json --fresh /path/to/fresh.json --out comparison.json
```

The self-comparison tests the comparator, not fresh Lean extraction. The hosted
workflow builds the original pinned Lean 4.37.0-rc1 and Mathlib revision and
extracts a new file, never reusing the released JSON as fresh output. The
original repository has no tracked Lake manifest, so the exact resolved
dependency lock and revisions are retained in the run artifact. Identical
original transitive environment is not established by the available source.
A different valid export returns DIFFERENT with field-level and edge-count
diagnostics; malformed input fails rather than becoming a passing comparison.
No H2/H3 confirmatory experiment or manuscript change is included.
