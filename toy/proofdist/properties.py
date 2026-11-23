"""
properties.py -- desirable properties of a proof-dissimilarity metric and
their (empirical or analytic) verification for each metric.

Empirical properties are tested on the universe U = {E, E', E+, G, F}
(plus an alpha-renamed copy of E).  Analytic properties are judgements
recorded with a justification (see THEORY_NOTES and the manuscript).

Marks:  "Y" satisfied,  "N" violated,  "P" partially / with caveats.
"""
import itertools
import math

EPS = 1e-9

PROPERTIES = [
    ("P1", "Reflexivity", "d(X,X)=0 for all X in U", "empirical"),
    ("P2", "Symmetry", "d(X,Y)=d(Y,X) for all X,Y in U", "empirical"),
    ("P3", "Triangle inequality", "d(X,Z) <= d(X,Y)+d(Y,Z) on all triples of U", "empirical"),
    ("P4", "α-invariance", "d(E, α-renamed E) = 0", "empirical"),
    ("P5", "Bureaucracy invariance", "d(E,E') <= 0.05 (E' differs only by lemma/let/β detours)", "empirical"),
    ("P6", "Granularity robustness", "d(E,E+) < min(d(E,G), d(E,F)) (finer encoding of E stays closer than other proofs)", "empirical"),
    ("P7", "Discrimination", "d(E,G) > 0.05 and d(E,F) > 0.05", "empirical"),
    ("P8", "Intuitive ordering", "d(E,E') < d(E,G) < d(E,F)", "empirical"),
    ("P9", "Effective computability", "decidable, and feasible on realistic proofs", "analytic"),
    ("P10", "Informal applicability", "can be evaluated on proofs as written by mathematicians", "analytic"),
]

# analytic judgements: metric name -> (P9, P10)
THEORY = {
    "Raw TED": ("Y", "N"),
    "α-TED": ("Y", "N"),
    "NF-TED": ("P", "N"),
    "Rule-profile": ("P", "N"),
    "Flow-linking": ("P", "N"),
    "Hypothesis-usage": ("P", "P"),
    "Signature": ("P", "P"),
    "Dependency-Jaccard": ("Y", "P"),
    "Dependency-GED": ("Y", "P"),
    "Axiomatic-strength": ("P", "P"),
    "MSC-EMD": ("Y", "P"),
    "Size-ratio": ("P", "P"),
    "Herbrand-witness": ("P", "P"),
    "Query-trace": ("P", "P"),
    "Witness-magnitude": ("P", "P"),
    "NCD-term": ("Y", "N"),
    "NCD-text": ("Y", "Y"),
    "Shortest 2-cell": ("P", "N"),
    "Identification-level": ("P", "N"),
}

THEORY_NOTES = {
    "NF-TED": "normalisation is computable but can be non-elementary in proof size",
    "Rule-profile": "requires normal forms (see NF-TED)",
    "Flow-linking": "requires normal forms and a flow-graph extraction",
    "Hypothesis-usage": "requires normal forms; for informal proofs, a careful reading",
    "Signature": "requires normal forms; informally, a vocabulary list",
    "Dependency-Jaccard": "informally: requires extracting the cited results",
    "Dependency-GED": "label-preserving GED is linear; informal use as above",
    "Axiomatic-strength": "nominal strength is read off declared foundations; minimal strength is undecidable in general",
    "MSC-EMD": "needs a human (or classifier) to tag lemmas",
    "Size-ratio": "size of normal form can explode; informally: page length",
    "Herbrand-witness": "equality of extracted functions is undecidable; estimated on a finite test set",
    "Query-trace": "as Herbrand-witness",
    "Witness-magnitude": "as Herbrand-witness",
    "NCD-term": "a computable approximation of the uncomputable information distance",
    "NCD-text": "as NCD-term; depends on wording and compressor",
    "Shortest 2-cell": "search is exponential; undecidable without strong normalisation",
    "Identification-level": "inherits the costs of its constituent relations",
}


def finite(x):
    return 1.0 if x == math.inf else x


def evaluate(metric, P, alphaE):
    """returns dict property-id -> mark, plus dict of evidence strings"""
    d = lambda a, b: metric.fn(a, b)
    U = [P[k] for k in ("E", "E'", "E+", "G", "F")]
    marks, ev = {}, {}

    vals = [d(X, X) for X in U]
    marks["P1"] = "Y" if all(abs(x) < EPS for x in vals) else "N"
    ev["P1"] = f"max d(X,X) = {max(vals):.3f}"

    asym = max(abs(finite(d(X, Y)) - finite(d(Y, X))) for X, Y in itertools.combinations(U, 2))
    marks["P2"] = "Y" if asym < EPS else "N"
    ev["P2"] = f"max |d(X,Y)-d(Y,X)| = {asym:.3f}"

    viol = 0
    worst = 0.0
    for X, Y, Z in itertools.permutations(U, 3):
        lhs, rhs = d(X, Z), d(X, Y) + d(Y, Z)
        if lhs > rhs + EPS:
            viol += 1
            worst = max(worst, finite(lhs) - finite(rhs))
    marks["P3"] = "Y" if viol == 0 else "N"
    ev["P3"] = f"{viol} violated triples (worst excess {worst:.3f})"

    a = d(P["E"], alphaE)
    marks["P4"] = "Y" if abs(a) < EPS else "N"
    ev["P4"] = f"d(E,αE) = {a:.3f}"

    b = d(P["E"], P["E'"])
    marks["P5"] = "Y" if b <= 0.05 else "N"
    ev["P5"] = f"d(E,E') = {b:.3f}"

    g = d(P["E"], P["E+"])
    dg, df = d(P["E"], P["G"]), d(P["E"], P["F"])
    marks["P6"] = "Y" if g < min(dg, df) - EPS else "N"
    ev["P6"] = f"d(E,E+) = {g:.3f} vs min(d(E,G),d(E,F)) = {min(dg, df):.3f}"

    marks["P7"] = "Y" if dg > 0.05 and df > 0.05 else ("P" if max(dg, df) > 0.05 else "N")
    ev["P7"] = f"d(E,G) = {dg:.3f}, d(E,F) = {df:.3f}"

    if b < dg - EPS and dg < df - EPS:
        marks["P8"] = "Y"
    elif b < min(dg, df) - EPS:
        marks["P8"] = "P"      # separates 'same' from the rest but mis-orders G/F
    else:
        marks["P8"] = "N"
    ev["P8"] = f"{b:.3f} / {dg:.3f} / {df:.3f}"

    marks["P9"], marks["P10"] = THEORY[metric.name]
    ev["P9"] = ev["P10"] = THEORY_NOTES.get(metric.name, "")
    return marks, ev
