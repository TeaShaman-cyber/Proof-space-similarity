# Similarity scores (s = 1 - d)

| Metric (Group) | (E,E') same | (E,G) similar | (E,F) dissimilar | order | (E,E+) |
|---|---|---|---|---|---|
| Raw TED (Syntactic) | 0.512 | 0.500 | 0.514 | N | 0.756 |
| α-TED (Syntactic) | 0.560 | 0.500 | 0.514 | P | 0.756 |
| NF-TED (Syntactic) | 1.000 | 0.512 | 0.552 | P | 0.779 |
| Rule-profile (Syntactic) | 1.000 | 0.729 | 0.643 | Y | 0.833 |
| Flow-linking (Structural) | 1.000 | 0.125 | 0.083 | Y | 0.429 |
| Hypothesis-usage (Structural) | 1.000 | 1.000 | 0.667 | N | 1.000 |
| Signature (Structural) | 1.000 | 0.462 | 0.429 | Y | 0.727 |
| Dependency-Jaccard (Dependency & Resource) | 1.000 | 0.429 | 0.333 | Y | 0.750 |
| Dependency-GED (Dependency & Resource) | 1.000 | 0.500 | 0.405 | Y | 0.839 |
| Axiomatic-strength (Dependency & Resource) | 1.000 | 1.000 | 0.333 | N | 1.000 |
| MSC-EMD (Dependency & Resource) | 1.000 | 0.652 | 0.407 | Y | 0.845 |
| Size-ratio (Dependency & Resource) | 1.000 | 0.907 | 0.830 | Y | 0.645 |
| Herbrand-witness (Semantic) | 1.000 | 0.160 | 1.000 | N | 1.000 |
| Query-trace (Semantic) | 1.000 | 0.142 | 1.000 | N | 1.000 |
| Witness-magnitude (Semantic) | 1.000 | 0.530 | 1.000 | N | 1.000 |
| NCD-term (Information-theoretic) | 0.930 | 0.429 | 0.352 | Y | 0.728 |
| NCD-text (Information-theoretic) | 0.306 | 0.304 | 0.272 | Y | 0.830 |
| Shortest 2-cell (Higher-categorical) | 0.067 | 0.000 | 0.000 | P | 0.000 |
| Identification-level (Higher-categorical) | 0.750 | 0.000 | 0.250 | P | 0.250 |

# Properties

| Metric (Group) | P1 | P2 | P3 | P4 | P5 | P6 | P7 | P8 | P9 | P10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Raw TED (Syntactic) | Y | Y | Y | N | N | Y | Y | N | Y | N |
| α-TED (Syntactic) | Y | Y | Y | Y | N | Y | Y | P | Y | N |
| NF-TED (Syntactic) | Y | Y | Y | Y | Y | Y | Y | P | P | N |
| Rule-profile (Syntactic) | Y | Y | Y | Y | Y | Y | Y | Y | P | N |
| Flow-linking (Structural) | Y | Y | Y | Y | Y | Y | Y | Y | P | N |
| Hypothesis-usage (Structural) | Y | Y | Y | Y | Y | N | P | N | P | P |
| Signature (Structural) | Y | Y | Y | Y | Y | Y | Y | Y | P | P |
| Dependency-Jaccard (Dependency & Resource) | Y | Y | Y | Y | Y | Y | Y | Y | Y | P |
| Dependency-GED (Dependency & Resource) | Y | Y | Y | Y | Y | Y | Y | Y | Y | P |
| Axiomatic-strength (Dependency & Resource) | Y | Y | Y | Y | Y | N | P | N | P | P |
| MSC-EMD (Dependency & Resource) | Y | Y | Y | Y | Y | Y | Y | Y | Y | P |
| Size-ratio (Dependency & Resource) | Y | Y | Y | Y | Y | N | Y | Y | P | P |
| Herbrand-witness (Semantic) | Y | Y | Y | Y | Y | N | P | N | P | P |
| Query-trace (Semantic) | Y | Y | Y | Y | Y | N | P | N | P | P |
| Witness-magnitude (Semantic) | Y | Y | Y | Y | Y | N | P | N | P | P |
| NCD-term (Information-theoretic) | N | N | Y | N | N | Y | Y | Y | Y | N |
| NCD-text (Information-theoretic) | N | N | Y | N | N | Y | Y | Y | Y | Y |
| Shortest 2-cell (Higher-categorical) | Y | Y | Y | Y | N | N | Y | P | P | N |
| Identification-level (Higher-categorical) | Y | Y | Y | Y | N | N | Y | P | P | N |

- P1 Reflexivity: d(X,X)=0 for all X in U
- P2 Symmetry: d(X,Y)=d(Y,X) for all X,Y in U
- P3 Triangle inequality: d(X,Z) <= d(X,Y)+d(Y,Z) on all triples of U
- P4 α-invariance: d(E, α-renamed E) = 0
- P5 Bureaucracy invariance: d(E,E') <= 0.05 (E' differs only by lemma/let/β detours)
- P6 Granularity robustness: d(E,E+) < min(d(E,G), d(E,F)) (finer encoding of E stays closer than other proofs)
- P7 Discrimination: d(E,G) > 0.05 and d(E,F) > 0.05
- P8 Intuitive ordering: d(E,E') < d(E,G) < d(E,F)
- P9 Effective computability: decidable, and feasible on realistic proofs
- P10 Informal applicability: can be evaluated on proofs as written by mathematicians

Sensitivity (Herbrand-witness distance E vs F): {'first element (x+b)': (0.0, {'[2, 3]': 7, '[2, 3, 5, 7]': 211}), 'second element (x+2b)': (1.0, {'[2, 3]': 13, '[2, 3, 5, 7]': 421})}

Identification levels: {
 "E,E'": "convertibility (2-cell)",
 "E,E+": "same Herbrand content",
 "E,G": "same conclusion (propositional truncation)",
 "E,F": "same Herbrand content",
 "E',E+": "same Herbrand content",
 "E',G": "same conclusion (propositional truncation)",
 "E',F": "same Herbrand content",
 "E+,G": "same conclusion (propositional truncation)",
 "E+,F": "same Herbrand content",
 "G,F": "same conclusion (propositional truncation)"
}
