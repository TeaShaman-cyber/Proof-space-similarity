"""
proofs.py -- the claim and five formal proofs of it.

CLAIM  ¬∃S. Fin(S) ∧ ((∀p. p∈S → Prime p) ∧ (∀p. Prime p → p∈S))
       "no finite set is exactly the set of primes"

E    Euclid, by contradiction, with named intermediate steps
E'   Euclid, written as a general lemma ("every finite S misses a prime")
     followed by a corollary                          -- intuitively SAME as E
E+   Euclid with the step  q∈S ⇒ q | ∏S  expanded into finer lemmas
                                                      -- intuitively SAME as E
G    Goldbach (1730): Fermat numbers are pairwise coprime + pigeonhole
                                                      -- intuitively SIMILAR
F    Furstenberg (1955): the evenly-spaced-integer topology
                                                      -- intuitively DISSIMILAR
"""
from .syntax import (v, n, fn, at, imp, neg, conj, all_, ex, V, C, ap, lam,
                     tlam, let, unpack, pack, pair, fst, snd)
from .library import prod, add1, lpf, F as Ferm, Mult, UMult, Comp

S, p = v("S"), v("p")

ALLP = all_("p", imp(at("Mem", p, S), at("Prime", p)))
COVER = all_("p", imp(at("Prime", p), at("Mem", p, S)))
BODY = ex("S", conj(at("Fin", S), conj(ALLP, COVER)))
CLAIM = neg(BODY)

# ------------------------------------------------------------------ E
_N = add1(prod(S))
_q = lpf(_N)
E = lam("H", BODY,
        unpack(V("H"), "S", "h",
               let("fin", fst(V("h")),
               let("cov", snd(snd(V("h"))),
               let("n2", ap(C("prod_ge2"), S, V("fin")),
               let("qp", ap(C("lpf_prime"), _N, V("n2")),
               let("qd", ap(C("lpf_dvd"), _N, V("n2")),
               let("qS", ap(V("cov"), _q, V("qp")),
               let("qprod", ap(C("dvd_prod"), S, _q, V("fin"), V("qS")),
                   ap(C("prime_dvd_succ"), _q, prod(S), V("qp"), V("qprod"), V("qd")))))))))))

# ------------------------------------------------------------------ E'
T = v("T")
_NT = add1(prod(T))
_qT = lpf(_NT)
_two = ap(C("prod_ge2"), T, V("f"))
LEMMA_STMT = ex("r", conj(at("Prime", v("r")), neg(at("Mem", v("r"), T))))
E_prime = let(
    "Lemma",
    tlam("T", lam("f", at("Fin", T),
         pack(_qT,
              pair(ap(C("lpf_prime"), _NT, _two),
                   lam("m", at("Mem", _qT, T),
                       ap(C("prime_dvd_succ"), _qT, prod(T),
                          ap(C("lpf_prime"), _NT, _two),
                          ap(C("dvd_prod"), T, _qT, V("f"), V("m")),
                          ap(C("lpf_dvd"), _NT, _two)))),
              LEMMA_STMT))),
    lam("K", BODY,
        unpack(V("K"), "U", "k",
               unpack(ap(V("Lemma"), v("U"), fst(V("k"))), "r", "hr",
                      ap(snd(V("hr")),
                         ap(snd(snd(V("k"))), v("r"), fst(V("hr"))))))))

# ------------------------------------------------------------------ E+
_rest = prod(fn("del", S, _q))
E_plus = lam("H", BODY,
        unpack(V("H"), "S", "h",
               let("fin", fst(V("h")),
               let("cov", snd(snd(V("h"))),
               let("n2", ap(C("prod_ge2"), S, V("fin")),
               let("qp", ap(C("lpf_prime"), _N, V("n2")),
               let("qd", ap(C("lpf_dvd"), _N, V("n2")),
               let("qS", ap(V("cov"), _q, V("qp")),
               let("split", ap(C("mem_split"), S, _q, V("fin"), V("qS")),
               let("qprod", ap(C("dvd_eq_r"), _q, prod(S), fn("mul", _q, _rest),
                               V("split"), ap(C("dvd_mul"), _q, _rest)),
                   ap(C("prime_dvd_succ"), _q, prod(S), V("qp"), V("qprod"), V("qd"))))))))))))

# ------------------------------------------------------------------ G (Goldbach)
k, i, j = v("k"), v("i"), v("j")
G = lam("H", BODY,
        unpack(V("H"), "S", "h",
               let("fin", fst(V("h")),
               let("cov", snd(snd(V("h"))),
               let("g", tlam("k", lam("l", at("Le", k, fn("card", S)),
                                      ap(V("cov"), lpf(Ferm(k)),
                                         ap(C("lpf_prime"), Ferm(k), ap(C("F_ge2"), k))))),
               unpack(ap(C("pigeon"), S, V("fin"), V("g")), "i", "h1",
               unpack(V("h1"), "j", "h2",
                      ap(C("fermat_coprime"), i, j, lpf(Ferm(i)), fst(V("h2")),
                         ap(C("lpf_prime"), Ferm(i), ap(C("F_ge2"), i)),
                         ap(C("lpf_dvd"), Ferm(i), ap(C("F_ge2"), i)),
                         ap(C("dvd_eq"), lpf(Ferm(i)), lpf(Ferm(j)), Ferm(j), snd(V("h2")),
                            ap(C("lpf_dvd"), Ferm(j), ap(C("F_ge2"), j)))))))))))

# ------------------------------------------------------------------ F (Furstenberg)
y = v("y")
_U = UMult(S)
F = lam("H", BODY,
        unpack(V("H"), "S", "h",
               let("fin", fst(V("h")),
               let("allp", fst(snd(V("h"))),
               let("cov", snd(snd(V("h"))),
               let("cl", ap(C("union_closed"), S, V("fin"),
                            tlam("p", lam("m", at("Mem", p, S),
                                          ap(C("mult_closed"), p, ap(V("allp"), p, V("m")))))),
               let("op", ap(C("closed_open"), _U, V("cl")),
               let("one", ap(C("one_comp"), S, V("allp")),
               unpack(ap(C("open_unbounded"), Comp(_U), V("op"), n(1), V("one"), n(1)), "y", "hy",
                      let("g2", ap(C("gt1_ge2"), y, fst(V("hy"))),
                          ap(C("comp_contra"), y, _U,
                             ap(C("mem_umult"), S, lpf(y), y,
                                ap(V("cov"), lpf(y), ap(C("lpf_prime"), y, V("g2"))),
                                ap(C("lpf_dvd"), y, V("g2"))),
                             snd(V("hy")))))))))))))

PROOFS = {"E": E, "E'": E_prime, "E+": E_plus, "G": G, "F": F}

DESCRIPTIONS = {
    "E": "Euclid, by contradiction",
    "E'": "Euclid, lemma + corollary",
    "E+": "Euclid, finer-grained",
    "G": "Goldbach (Fermat numbers)",
    "F": "Furstenberg (topology)",
}

# intuitive classes of the three main pairs
MAIN_PAIRS = [("E", "E'", "same"), ("E", "G", "similar"), ("E", "F", "dissimilar")]


def alpha_variant(M):
    """rename every binder of M (used to test alpha-invariance)"""
    from .logic import (Lam, Unpack, Let, TLam, p_subst, pt_tsubst, Var, TVar,
                        _children, _replace)
    if isinstance(M, Lam):
        z = M.h + "_r"
        return Lam(z, M.ann, alpha_variant(p_subst(M.body, M.h, Var(z))))
    if isinstance(M, Let):
        z = M.h + "_r"
        return Let(z, alpha_variant(M.m), alpha_variant(p_subst(M.body, M.h, Var(z))))
    if isinstance(M, Unpack):
        zx, zh = M.x + "_r", M.h + "_r"
        body = pt_tsubst(M.body, M.x, TVar(zx))
        body = p_subst(body, M.h, Var(zh))
        return Unpack(alpha_variant(M.m), zx, zh, alpha_variant(body))
    if isinstance(M, TLam):
        zx = M.x + "_r"
        return TLam(zx, alpha_variant(pt_tsubst(M.body, M.x, TVar(zx))))
    out = M
    for fld, ch in _children(M):
        out = _replace(out, fld, alpha_variant(ch))
    return out
