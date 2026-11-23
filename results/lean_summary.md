# Lean/Mathlib study — pooled similarity to base (mean over theorems)

| Metric (Group) | same | similar | dissimilar | order | k/3 | finer |
|---|---|---|---|---|---|---|
| Source-edit (Syntactic) | 0.266 | 0.168 | 0.186 | P | 1 | 0.453 |
| Term-TED (Syntactic) | 0.479 | 0.341 | 0.236 | P | 1 | 0.429 |
| NF-TED (Syntactic) | 0.806 | 0.401 | 0.135 | Y | 3 | 0.463 |
| Rule-profile (Syntactic) | 0.758 | 0.523 | 0.129 | Y | 3 | 0.432 |
| Vocabulary (Structural) | 0.933 | 0.498 | 0.261 | P | 2 | 0.685 |
| Typeclass-footprint (Structural) | 1.000 | 0.833 | 0.333 | P | 1 | 0.833 |
| Binder-profile (Structural) | 0.642 | 0.221 | 0.191 | P | 2 | 0.595 |
| Direct-premises (Dependency & Resource) | 0.982 | 0.271 | 0.123 | P | 2 | 0.457 |
| Dependency-Jaccard (Dependency & Resource) | 1.000 | 0.656 | 0.447 | Y | 3 | 0.782 |
| Dependency-GED (Dependency & Resource) | 1.000 | 0.747 | 0.524 | Y | 3 | 0.852 |
| Axiom-profile (Dependency & Resource) | 1.000 | 1.000 | 1.000 | N | 0 | 1.000 |
| Module-EMD (Dependency & Resource) | 0.990 | 0.776 | 0.702 | P | 2 | 0.828 |
| Size-ratio (Dependency & Resource) | 0.758 | 0.561 | 0.143 | P | 2 | 0.437 |
| Kernel-defeq (Semantic) | 1.000 | 1.000 | 1.000 | N | 0 | 1.000 |
| NCD-source (Information-theoretic) | 0.434 | 0.274 | 0.246 | P | 2 | 0.541 |
| NCD-term (Information-theoretic) | 0.556 | 0.247 | 0.109 | Y | 3 | 0.351 |
| Shortest 2-cell (Higher-categorical) | 0.000 | 0.000 | 0.000 | N | 0 | 0.000 |
| Identification-level (Higher-categorical) | 0.333 | 0.000 | 0.000 | N | 0 | 0.000 |

# Properties

| Metric | P1 | P2 | P3 | P4 | P5 | P6 | P7 | P8 | P9 | P10 | score |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Source-edit | Y | Y | Y | N | N | Y | Y | P | Y | Y | 7.5 |
| Term-TED | Y | Y | Y | Y | N | P | Y | N | P | N | 6 |
| NF-TED | Y | Y | Y | Y | N | P | Y | Y | P | N | 7 |
| Rule-profile | Y | Y | Y | Y | P | N | Y | P | P | N | 6.5 |
| Vocabulary | Y | Y | Y | Y | P | P | Y | P | Y | P | 8 |
| Typeclass-footprint | Y | Y | Y | Y | Y | N | N | N | Y | P | 6.5 |
| Binder-profile | Y | Y | Y | Y | N | P | Y | P | Y | N | 7 |
| Direct-premises | Y | Y | Y | Y | P | P | Y | P | Y | P | 8 |
| Dependency-Jaccard | Y | Y | Y | Y | Y | P | Y | Y | Y | P | 9 |
| Dependency-GED | Y | Y | Y | Y | Y | P | Y | Y | Y | P | 9 |
| Axiom-profile | Y | Y | Y | Y | Y | N | N | N | Y | N | 6 |
| Module-EMD | Y | Y | Y | Y | Y | P | Y | P | Y | P | 8.5 |
| Size-ratio | Y | Y | Y | Y | P | N | Y | P | P | P | 7 |
| Kernel-defeq | Y | Y | Y | Y | Y | N | N | N | Y | N | 6 |
| NCD-source | N | N | Y | N | N | Y | Y | P | Y | Y | 5.5 |
| NCD-term | N | N | Y | N | N | Y | Y | Y | Y | N | 5 |
| Shortest 2-cell | Y | Y | Y | Y | N | N | Y | N | P | N | 5.5 |
| Identification-level | Y | Y | Y | Y | N | N | Y | N | P | N | 5.5 |

TED approximated by pq-grams for: ['NF-TED', 'Term-TED'] (use --exact-ted for exact)
