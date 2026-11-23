# Proof-space-similarity

Code, Lean sources and data for

> **How Far Apart Are Two Proofs? Measuring Proof Dissimilarity in a Proof Kernel and in Lean/Mathlib**
> Nikolaos Nikolaou (University College London), 2026.

We now live in the age of machine-generated mathematics. This project asks how far apart two proofs of the same theorem are, and what shape the *proof space* they inhabit has. It defines dissimilarity measures in six families (syntactic, structural, dependency & resource, semantic, information-theoretic, higher-categorical) and ten desirable properties. These are evaluated in two settings:

1. **Kernel study:** a small Curry–Howard kernel with five machine-checked proofs that there are infinitely many primes (Euclid, a rewrite of Euclid, a finer-grained Euclid, Goldbach, Furstenberg). Includes Herbrand-witness extraction by realizability.
2. **Lean 4 / Mathlib study:** three theorems (infinitude of primes, irrationality of √2, Gauss's sum), 19 proofs plus 3 α-variants, and 18 measures extracted automatically from the elaborated proof terms and the Mathlib dependency closure.

The paper is available on arXiv (identifier to be added).

## Repository layout

```
toy/                     Kernel study (pure Python, standard library only)
  proofdist/             kernel, proofs, lemma library, realizability, metrics, properties
  run_all.py             regenerates every kernel-study table  -> toy/results/
ProofDist/               Lean 4 proofs and the exporter
  Primes.lean            E, E', E+, Eα, M, G, F (Furstenberg), Eu (Euler/Erdős)
  Sqrt2.lean             P, P', P+, Pα, T (Tennenbaum), V (2-adic valuation), R (via ℝ)
  Gauss.lean             I, I', I+, Iα, Gp (pairing), H (hockey stick), B (Bernoulli)
  Exporter.lean          proof terms, local normal forms, constants, axioms, dependency closure
  RunExport.lean         writes export/proofs.json
export/proofs.json       exported proof data used for all Lean results
analysis/                Lean-study metrics and properties, post-hoc analyses, figures, survey
results/                 generated Lean-study tables (CSV / LaTeX / JSON)
survey/                  human-rating instrument (51 proof pairs, 1–7 scale)
scripts/                 build and export/analysis pipelines
```

## Reproducing the results

**Kernel study** (Python ≥ 3.9; matplotlib optional, for the figure):

```bash
cd toy && python3 run_all.py && python3 make_figure.py
```

**Lean study.** The Lean toolchain (`v4.37.0-rc1`) and the Mathlib revision are pinned in `lean-toolchain` and `lakefile.toml`.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # install elan once
scripts/build.sh                  # lake exe cache get && lake build
scripts/export_and_analyse.sh     # export -> analysis/*.py -> results/
```

To rerun only the analysis from the released export, without Lean:

```bash
python3 analysis/lean_study.py
python3 analysis/independence_check.py
python3 analysis/spearman_roles.py
python3 analysis/cross_theorem.py
python3 analysis/posthoc_module_idf.py
python3 analysis/make_radar.py --vertical   # needs matplotlib
```

`analysis/make_mock_export.py` builds a *synthetic* export, for testing the pipeline only. Its numbers are meaningless.

## Notes

- The roles (same / finer / similar / dissimilar) are the author's stipulation. `survey/` contains an instrument for validating them with human ratings.
- `analysis/posthoc_module_idf.py` and `analysis/spearman_roles.py` are post-hoc analyses (not pre-registered), and the paper labels them as such.
- This work was carried out with substantial assistance from the large language model Claude (Anthropic). See the statement on the use of AI in the paper.

## Licence

- **Code** (Python, Lean sources, scripts): MIT. See [`LICENSE`](LICENSE).
- **Data** (`export/`, `results/`, `toy/results/`, `survey/`): Creative Commons Attribution 4.0 International (CC-BY 4.0). See [`LICENSE-DATA`](LICENSE-DATA). Please credit the paper below when reusing the data.

## Citation

Please cite the arXiv version of the paper (identifier to be added).
