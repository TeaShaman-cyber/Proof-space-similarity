#!/usr/bin/env python3
"""
make_survey.py -- instrument for collecting human similarity ratings.

Writes survey/pairs.csv: every within-theorem pair of proofs (α-variants
excluded), in randomised order with randomised left/right placement, with
a 1-7 Likert column ("1 = the same proof, 7 = completely different proofs").
Raters see the informal sketches in survey/sketches.md.  Ratings can then be
correlated with every metric (Spearman) to replace the author-stipulated
"same / similar / dissimilar" labels with empirical ground truth.
"""
import csv
import itertools
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

SKETCHES = {
    "primes": {
        "E": "Assume S is a finite set of all primes. Let N = ∏S + 1 and q its least prime factor. Then q ∈ S, so q | ∏S and q | N, hence q | 1.",
        "E'": "Lemma: every finite set T of primes misses a prime (least prime factor of ∏T + 1). Corollary: the primes are not a finite set.",
        "E+": "As E, but q | ∏S is shown by splitting ∏S = q · ∏(S∖{q}), and q | 1 is refuted by q ≤ 1 < 2 ≤ q.",
        "M": "Mathlib's theorem: for every n there is a prime p ≥ n (via the least prime factor of n! + 1). Apply it with n = max S + 1.",
        "G": "Fermat numbers 2^(2^i)+1 are pairwise coprime. Their least prime factors for i = 0..|S| are |S|+1 primes in S; by pigeonhole two coincide, contradicting coprimality.",
        "F": "Topologise ℤ by arithmetic progressions. Each pℤ is closed; a finite union of them is ℤ∖{±1}, so {±1} would be open, but nonempty open sets are infinite.",
        "Eu": "The sum of 1/p over primes diverges (Euler/Erdős). If there were finitely many primes the sum would be finite.",
    },
    "sqrt2": {
        "P": "If a² = 2b² then a is even, a = 2c, so b² = 2c², so b is even, b = 2d, and c² = 2d² with c < a; by strong induction d = 0, so b = 0.",
        "P'": "Lemma 1: 2 | n² ⇒ 2 | n. Lemma 2 (descent): a² = 2b² ⇒ a = 2c, b = 2d, c² = 2d². Conclude by strong induction.",
        "P+": "As P, with 2 | n² ⇒ 2 | n proved by checking n even/odd, and each cancellation of a factor 2 done explicitly.",
        "T": "Tennenbaum: if a² = 2b² with b > 0 then b < a < 2b and (2b − a)² = 2(a − b)² with a − b < b; strong induction on b.",
        "V": "Compare the exponent of 2 in a² (even) and in 2b² (odd) using unique factorisation.",
        "R": "Mathlib's theorem that √2 is irrational (over ℝ): if b ≠ 0 then √2 = a/b would be rational.",
    },
    "gauss": {
        "I": "Induction on n: add n + 1 to both sides and simplify.",
        "I'": "Induction written as an explicit recursion, with the inductive step isolated as a lemma.",
        "I+": "Induction with each algebraic rewriting step justified individually (no automatic ring normalisation).",
        "Gp": "Gauss pairing: write the sum forwards and backwards; each pair sums to n, there are n + 1 pairs.",
        "H": "Hockey-stick identity: ∑ C(i,1) = C(n+1,2), and C(n+1,2)·2 = (n+1)n.",
        "B": "Faulhaber's formula with Bernoulli numbers B₀ = 1, B₁ = −1/2, specialised to first powers.",
    },
}


def main(seed=2026):
    rnd = random.Random(seed)
    os.makedirs(os.path.join(ROOT, "survey"), exist_ok=True)
    rows = []
    for thm, sk in SKETCHES.items():
        for a, b in itertools.combinations(sk, 2):
            if rnd.random() < 0.5:
                a, b = b, a
            rows.append((thm, a, b))
    rnd.shuffle(rows)
    with open(os.path.join(ROOT, "survey", "pairs.csv"), "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["item", "theorem", "proof_A", "proof_B", "rating_1to7", "comment"])
        for k, (t, a, b) in enumerate(rows, 1):
            w.writerow([k, t, a, b, "", ""])
    with open(os.path.join(ROOT, "survey", "sketches.md"), "w", encoding="utf-8") as f:
        f.write("# Proof sketches for the similarity survey\n\nRate each pair from 1 (the same proof) to 7 (completely different proofs).\n")
        for thm, sk in SKETCHES.items():
            f.write(f"\n## {thm}\n\n")
            for lab, txt in sk.items():
                f.write(f"- **{lab}**: {txt}\n")
    print(f"wrote survey/pairs.csv ({len(rows)} pairs) and survey/sketches.md")


if __name__ == "__main__":
    main()
