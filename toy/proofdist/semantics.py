"""
semantics.py -- realizability evaluator / Herbrand-witness extraction.

The claim proved is  ¬∃S. Fin(S) ∧ (∀p. p∈S → Prime p) ∧ (∀p. Prime p → p∈S).
A proof is a function that, given a realizer of the antecedent, returns ⊥.
We feed it a *test set* S of primes together with a realizer of the
"cover" hypothesis that answers each query p by checking p ∈ S and raises
Counterexample(p) as soon as a prime outside S is queried.  This is the
Kreisel no-counterexample / Herbrand reading of a refutation: running the
proof against a purported finite cover produces a concrete prime the cover
misses.  We record the witness and the full trace of cover queries.
"""
from math import prod as _prod
from .logic import (Var, Const, Lam, App, TLam, TApp, Pair, Fst, Snd, Pack,
                    Unpack, Abort, Let, TVar, TNum, TFn)
from .library import LIBRARY, Contradiction


def _lpf(m: int) -> int:
    m = abs(m)
    if m < 2:
        raise ValueError("lpf of m<2")
    if m % 2 == 0:
        return 2
    k = 3
    while k * k <= m:
        if m % k == 0:
            return k
        k += 2
    return m


FUNCS = {
    "prod": lambda s: _prod(s),
    "add": lambda a, b: a + b,
    "mul": lambda a, b: a * b,
    "del": lambda s, q: frozenset(s) - {q},
    "lpf": _lpf,
    "F": lambda i: 2 ** (2 ** i) + 1,
    "card": lambda s: len(s),
    "Mult": lambda p: ("Mult", p),
    "UMult": lambda s: ("UMult", s),
    "Comp": lambda X: ("Comp", X),
}


def eval_t(t, tenv):
    if isinstance(t, TVar):
        return tenv[t.name]
    if isinstance(t, TNum):
        return t.n
    return FUNCS[t.f](*[eval_t(a, tenv) for a in t.args])


def eval_p(M, penv, tenv):
    if isinstance(M, Var):
        return penv[M.h]
    if isinstance(M, Const):
        return LIBRARY[M.name].realizer
    if isinstance(M, Lam):
        return lambda r, M=M: eval_p(M.body, {**penv, M.h: r}, tenv)
    if isinstance(M, App):
        f = eval_p(M.f, penv, tenv)
        a = eval_p(M.a, penv, tenv)        # call-by-value
        return f(a)
    if isinstance(M, TLam):
        return lambda val, M=M: eval_p(M.body, penv, {**tenv, M.x: val})
    if isinstance(M, TApp):
        return eval_p(M.f, penv, tenv)(eval_t(M.t, tenv))
    if isinstance(M, Pair):
        return (eval_p(M.a, penv, tenv), eval_p(M.b, penv, tenv))
    if isinstance(M, Fst):
        return eval_p(M.m, penv, tenv)[0]
    if isinstance(M, Snd):
        return eval_p(M.m, penv, tenv)[1]
    if isinstance(M, Pack):
        return (eval_t(M.t, tenv), eval_p(M.m, penv, tenv))
    if isinstance(M, Unpack):
        tv, r = eval_p(M.m, penv, tenv)
        return eval_p(M.body, {**penv, M.h: r}, {**tenv, M.x: tv})
    if isinstance(M, Abort):
        eval_p(M.m, penv, tenv)
        raise Contradiction()
    if isinstance(M, Let):
        r = eval_p(M.m, penv, tenv)
        return eval_p(M.body, {**penv, M.h: r}, tenv)
    raise TypeError(M)


class Counterexample(Exception):
    def __init__(self, p):
        self.p = p


def run(M, S):
    """Run proof M against the finite set S of primes.
    Returns (witness prime not in S, list of cover queries)."""
    S = frozenset(S)
    trace = []

    def cover(pp):
        def w(_prime_realizer):
            trace.append(pp)
            if pp in S:
                return None
            raise Counterexample(pp)
        return w

    allp = lambda pp: (lambda m: None)
    H = (S, (None, (allp, cover)))
    try:
        eval_p(M, {}, {})(H)
    except Counterexample as e:
        return e.p, trace
    raise RuntimeError("proof terminated without exhibiting a counterexample")


def first_primes(k):
    out, m = [], 2
    while len(out) < k:
        if _lpf(m) == m:
            out.append(m)
        m += 1
    return out


def test_sets(k=10):
    """all subsets of the first k primes"""
    P = first_primes(k)
    for mask in range(1 << k):
        yield frozenset(P[t] for t in range(k) if mask >> t & 1)
