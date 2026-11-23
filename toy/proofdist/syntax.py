"""Convenience constructors for formulas, terms and proof terms."""
from .logic import (TVar, TNum, TFn, Atom, Bot, Imp, And, Forall, Exists,
                    Var, Const, Lam, App, TLam, TApp, Pair, Fst, Snd, Pack,
                    Unpack, Abort, Let)


def v(x):
    return TVar(x)


def n(k):
    return TNum(k)


def fn(f, *args):
    return TFn(f, tuple(args))


def at(p, *args):
    return Atom(p, tuple(args))


BOT = Bot()


def imp(*fs):
    """right-associated implication imp(A,B,C) = A -> (B -> C)"""
    out = fs[-1]
    for F in reversed(fs[:-1]):
        out = Imp(F, out)
    return out


def neg(F):
    return Imp(F, Bot())


def conj(a, b):
    return And(a, b)


def all_(xs, body):
    for x in reversed(xs.split()):
        body = Forall(x, body)
    return body


def ex(xs, body):
    for x in reversed(xs.split()):
        body = Exists(x, body)
    return body


# ---- proof-term helpers
def V(h):
    return Var(h)


def C(name):
    return Const(name)


def ap(f, *args):
    """mixed application: TFn/TVar/TNum args -> TApp, proof args -> App"""
    out = f
    for a in args:
        if isinstance(a, (TVar, TNum, TFn)):
            out = TApp(out, a)
        else:
            out = App(out, a)
    return out


def lam(h, ann, body):
    return Lam(h, ann, body)


def tlam(x, body):
    return TLam(x, body)


def let(h, m, body):
    return Let(h, m, body)


def unpack(m, x, h, body):
    return Unpack(m, x, h, body)


def pack(t, m, ann):
    return Pack(t, m, ann)


def pair(a, b):
    return Pair(a, b)


def fst(m):
    return Fst(m)


def snd(m):
    return Snd(m)
