# Kernel study

This folder holds the first study in the paper *How Far Apart Are Two Proofs?*. It uses a small Curry–Howard kernel with five machine-checked proofs that there are infinitely many primes: Euclid (E), Euclid as lemma + corollary (E'), Euclid written out in finer detail (E+), Goldbach (G) and Furstenberg (F). It implements 19 dissimilarity measures in six families and 10 desirable properties.

```bash
python3 run_all.py        # stdlib only, Python >= 3.9; writes results/
python3 make_figure.py    # optional, needs matplotlib
```

```
proofdist/logic.py       kernel: terms, formulas, proof terms, type checker with flow tags,
                         reduction, normalisation, α-canonical forms
proofdist/library.py     lemma library: statements, dependencies, MSC codes, realizers
proofdist/proofs.py      the claim and the five proof terms
proofdist/semantics.py   realizability evaluator; Herbrand-witness extraction
proofdist/metrics.py     proof profiles and the 19 measures
proofdist/properties.py  properties P1–P10 and their verification
texts/                   informal proof texts (used by NCD-text)
results/                 generated tables (CSV / LaTeX / JSON)
```

Caveats: the proofs are formalised by hand, and lemmas are taken as axioms with declared dependencies. MSC codes and strength levels are author judgements. Herbrand content is sampled on the 1,024 subsets of the first ten primes.
