"""
library.py -- the shared lemma library.

Every lemma has
  formula  : its statement (used by the type checker)
  deps     : direct dependencies (other lemmas or foundation nodes)
  msc      : MSC2020 code(s) assigned by the author (judgement call, see paper)
  realizer : a curried Python function realising the statement (used by the
             realizability evaluator in semantics.py).  Atomic statements are
             realised by None unless they carry data (Closed/Open: a modulus
             function; Mem(y, UMult(S)): the prime p in S dividing y).

Foundation nodes carry a proof-theoretic strength level (see STRENGTH_SCALE).
"""
from dataclasses import dataclass, field
from math import lcm
from typing import Callable, List

from .syntax import v, n, fn, at, imp, neg, conj, all_, ex, BOT


class Contradiction(Exception):
    """raised when a realizer of an absurd lemma is actually invoked"""


@dataclass
class Lemma:
    formula: object
    deps: List[str]
    msc: List[str]
    realizer: Callable
    note: str = ""


# ------------------------------------------------------------- strength scale
STRENGTH_SCALE = {
    0: "IΔ0",
    1: "IΔ0+Ω1",
    2: "IΔ0+exp",
    3: "RCA0",
    4: "ACA0",
    5: "Z2",
    6: "third-order arithmetic",
}

FOUNDATIONS = {
    "Logic": 0,
    "PA_basic": 0,           # open axioms of discretely ordered semiring
    "IDelta0": 0,            # bounded induction / least-number principle
    "Exp": 2,                # totality of x -> 2^x
    "FiniteSetCoding": 2,    # finite sets coded as numbers, card, prod
    "SecondOrderSets": 3,    # sets of integers with Δ0-comprehension
    "FamiliesOfSets": 6,     # arbitrary families of sets (topologies)
}

S, p, q, a, b, c, d, i, j, x, y, X, N_ = (v(t) for t in
                                         "S p q a b c d i j x y X N".split())


def prod(t):
    return fn("prod", t)


def add1(t):
    return fn("add", t, n(1))


def lpf(t):
    return fn("lpf", t)


def F(t):
    return fn("F", t)


L = {}

# ------------------------------------------------------------- internal nodes
# (intermediate lemmas that are dependencies only; formula None)
for name, deps, msc in [
    ("dvd_basic", ["PA_basic", "Logic"], ["11A05"]),
    ("prime_def", ["dvd_basic"], ["11A41"]),
    ("lpf_def", ["dvd_basic", "IDelta0", "prime_def"], ["11A51"]),
    ("prod_def", ["FiniteSetCoding", "PA_basic", "IDelta0"], ["11A25"]),
    ("fermat_def", ["Exp", "PA_basic"], ["11A51"]),
    ("fermat_prod", ["fermat_def", "IDelta0"], ["11A51"]),
    ("parity", ["PA_basic"], ["11A05"]),
    ("division", ["PA_basic", "IDelta0"], ["11A05"]),
    ("lcm_def", ["dvd_basic"], ["11A05"]),
    ("ap_def", ["SecondOrderSets", "PA_basic"], ["11B25"]),
    ("topology_ax", ["FamiliesOfSets", "ap_def", "lcm_def"], ["54A05"]),
]:
    L[name] = Lemma(None, deps, msc, None, "internal")

# ------------------------------------------------------------- Euclid lemmas
L["prod_ge2"] = Lemma(
    all_("S", imp(at("Fin", S), at("Ge2", add1(prod(S))))),
    ["prod_def"], ["11A25"],
    lambda S: lambda fin: None,
    "prod(S)+1 >= 2 for finite S")

L["lpf_prime"] = Lemma(
    all_("N", imp(at("Ge2", N_), at("Prime", lpf(N_)))),
    ["lpf_def"], ["11A51"],
    lambda N: lambda r: None,
    "the least factor >1 of N>=2 is prime")

L["lpf_dvd"] = Lemma(
    all_("N", imp(at("Ge2", N_), at("Dvd", lpf(N_), N_))),
    ["lpf_def"], ["11A51"],
    lambda N: lambda r: None,
    "lpf(N) divides N")

L["dvd_prod"] = Lemma(
    all_("S q", imp(at("Fin", S), at("Mem", q, S), at("Dvd", q, prod(S)))),
    ["prod_def", "dvd_basic"], ["11A05"],
    lambda S: lambda q: lambda fin: lambda m: None,
    "a member of S divides prod(S)")


def _contra(*_):
    raise Contradiction()


L["prime_dvd_succ"] = Lemma(
    all_("q a", imp(at("Prime", q), at("Dvd", q, a), at("Dvd", q, add1(a)), BOT)),
    ["dvd_basic", "prime_def"], ["11A41"],
    lambda q: lambda a: lambda r1: lambda r2: lambda r3: _contra(),
    "a prime cannot divide both a and a+1")

# fine-grained replacements for dvd_prod (used by E+)
L["mem_split"] = Lemma(
    all_("S q", imp(at("Fin", S), at("Mem", q, S),
                    at("Eq", prod(S), fn("mul", q, prod(fn("del", S, q)))))),
    ["prod_def", "FiniteSetCoding"], ["11A25"],
    lambda S: lambda q: lambda fin: lambda m: None,
    "prod(S) = q * prod(S minus q) for q in S")

L["dvd_mul"] = Lemma(
    all_("a b", at("Dvd", a, fn("mul", a, b))),
    ["dvd_basic"], ["11A05"],
    lambda a: lambda b: None,
    "a | a*b")

L["dvd_eq_r"] = Lemma(
    all_("a c d", imp(at("Eq", c, d), at("Dvd", a, d), at("Dvd", a, c))),
    ["Logic"], ["03B10"],
    lambda a: lambda c: lambda d: lambda e: lambda r: None,
    "rewrite the dividend along an equation")

# ------------------------------------------------------------- Goldbach lemmas
L["F_ge2"] = Lemma(
    all_("i", at("Ge2", F(i))),
    ["fermat_def"], ["11A51"],
    lambda i: None,
    "Fermat numbers are >= 2")


def _pigeon(S):
    def with_fin(fin):
        def with_g(g):
            k = len(S)
            for ii in range(k + 1):        # query membership of lpf(F_i), i=0..|S|
                g(ii)(None)
            from .semantics import FUNCS
            vals = [FUNCS["lpf"](FUNCS["F"](ii)) for ii in range(k + 1)]
            for jj in range(k + 1):
                for ii in range(jj):
                    if vals[ii] == vals[jj]:
                        return (ii, (jj, (None, None)))
            raise Contradiction()
        return with_g
    return with_fin


L["pigeon"] = Lemma(
    all_("S", imp(at("Fin", S),
                  all_("i", imp(at("Le", i, fn("card", S)), at("Mem", lpf(F(i)), S))),
                  ex("i j", conj(at("Lt", i, j), at("Eq", lpf(F(i)), lpf(F(j))))))),
    ["FiniteSetCoding", "IDelta0", "Exp"], ["05D10"],
    _pigeon,
    "pigeonhole: |S|+1 values in S collide")

L["fermat_coprime"] = Lemma(
    all_("i j q", imp(at("Lt", i, j), at("Prime", q), at("Dvd", q, F(i)),
                      at("Dvd", q, F(j)), BOT)),
    ["fermat_prod", "dvd_basic", "prime_def", "parity"], ["11A05"],
    lambda i: lambda j: lambda q: lambda r1: lambda r2: lambda r3: lambda r4: _contra(),
    "distinct Fermat numbers are coprime")

L["dvd_eq"] = Lemma(
    all_("a b c", imp(at("Eq", a, b), at("Dvd", b, c), at("Dvd", a, c))),
    ["Logic"], ["03B10"],
    lambda a: lambda b: lambda c: lambda e: lambda r: None,
    "rewrite the divisor along an equation")

# ------------------------------------------------------------- Furstenberg lemmas
def Mult(t):
    return fn("Mult", t)


def UMult(t):
    return fn("UMult", t)


def Comp(t):
    return fn("Comp", t)


L["mult_closed"] = Lemma(
    all_("p", imp(at("Prime", p), at("Closed", Mult(p)))),
    ["topology_ax", "ap_def", "division"], ["54A05", "11B25"],
    lambda p: lambda r: (lambda xx: p),     # x not in pZ  =>  x+pZ misses pZ
    "pZ is closed (its complement is a union of progressions)")

L["union_closed"] = Lemma(
    all_("S", imp(at("Fin", S), all_("p", imp(at("Mem", p, S), at("Closed", Mult(p)))),
                  at("Closed", UMult(S)))),
    ["topology_ax", "FiniteSetCoding"], ["54A05"],
    lambda S: lambda fin: lambda f: (lambda xx: lcm(*[f(pp)(None)(xx) for pp in sorted(S)])),
    "finite unions of closed sets are closed")

L["closed_open"] = Lemma(
    all_("X", imp(at("Closed", X), at("Open", Comp(X)))),
    ["topology_ax"], ["54A05"],
    lambda X: lambda cl: cl,
    "complements of closed sets are open")

L["one_comp"] = Lemma(
    all_("S", imp(all_("p", imp(at("Mem", p, S), at("Prime", p))),
                  at("Mem", n(1), Comp(UMult(S))))),
    ["ap_def", "prime_def", "dvd_basic"], ["11A41"],
    lambda S: lambda allp: None,
    "1 is not a multiple of any prime")


def _open_unbounded(X):
    def w_op(op):
        def w_x(xx):
            def w_m(m):
                def w_n(nn):
                    bb = op(xx)
                    k = 1
                    while xx + k * bb <= nn:
                        k += 1
                    return (xx + k * bb, (None, None))
                return w_n
            return w_m
        return w_x
    return w_op


L["open_unbounded"] = Lemma(
    all_("X", imp(at("Open", X),
                  all_("x", imp(at("Mem", x, X),
                                all_("N", ex("y", conj(at("Gt", y, N_), at("Mem", y, X)))))))),
    ["topology_ax", "ap_def"], ["54A05", "11B25"],
    _open_unbounded,
    "a nonempty open set contains arbitrarily large elements")

L["gt1_ge2"] = Lemma(
    all_("y", imp(at("Gt", y, n(1)), at("Ge2", y))),
    ["PA_basic"], ["03F30"],
    lambda y: lambda r: None,
    "y > 1 implies y >= 2")

L["mem_umult"] = Lemma(
    all_("S p y", imp(at("Mem", p, S), at("Dvd", p, y), at("Mem", y, UMult(S)))),
    ["ap_def", "dvd_basic"], ["11A05", "03E20"],
    lambda S: lambda p: lambda y: lambda m: lambda dv: p,
    "a multiple of some p in S lies in the union")

L["comp_contra"] = Lemma(
    all_("y X", imp(at("Mem", y, X), at("Mem", y, Comp(X)), BOT)),
    ["SecondOrderSets", "Logic"], ["03E20"],
    lambda y: lambda X: lambda m1: lambda m2: _contra(),
    "nothing lies in a set and its complement")

LIBRARY = L


def transitive_deps(names):
    """closure of dependencies (lemma and foundation nodes) plus edge set"""
    seen, edges, stack = set(), set(), list(names)
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        for w in (L[u].deps if u in L else []):
            edges.add((u, w))
            stack.append(w)
    return seen, edges


def strength(names):
    nodes, _ = transitive_deps(names)
    return max([FOUNDATIONS[u] for u in nodes if u in FOUNDATIONS] or [0])
