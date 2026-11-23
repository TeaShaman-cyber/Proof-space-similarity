"""
logic.py -- a small Curry-Howard kernel for first-order natural deduction.

Contents
  * first-order terms and formulas (atoms carry an optional *flow tag* that is
    ignored by equality; tags are used to compute Lambek/Dosen-style flow graphs)
  * proof terms (lambda, application, forall-intro/elim, pairs, exists-intro/elim,
    ex-falso, let)
  * capture-avoiding substitution (proof variables and term variables)
  * a type checker that, as a side effect, merges flow tags of atom occurrences
    that the derivation identifies (union-find)
  * one-step reduction (beta, forall-beta, pair-beta, exists-beta, zeta/let)
  * normal-order normalisation with step counting, all-one-step-reducts
  * alpha-canonical renaming and tree views used by the metrics.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Tuple, Optional, Dict, List
import itertools

# ---------------------------------------------------------------- fresh names
_counter = itertools.count()


def fresh(base: str) -> str:
    base = base.split("#")[0]
    return f"{base}#{next(_counter)}"


# ---------------------------------------------------------------- terms
@dataclass(frozen=True)
class TVar:
    name: str

    def __repr__(self):
        return self.name


@dataclass(frozen=True)
class TNum:
    n: int

    def __repr__(self):
        return str(self.n)


@dataclass(frozen=True)
class TFn:
    f: str
    args: Tuple

    def __repr__(self):
        return f"{self.f}({', '.join(map(repr, self.args))})"


def t_fv(t) -> set:
    if isinstance(t, TVar):
        return {t.name}
    if isinstance(t, TNum):
        return set()
    out = set()
    for a in t.args:
        out |= t_fv(a)
    return out


def t_subst(t, x: str, s):
    if isinstance(t, TVar):
        return s if t.name == x else t
    if isinstance(t, TNum):
        return t
    return TFn(t.f, tuple(t_subst(a, x, s) for a in t.args))


def t_symbols(t) -> set:
    if isinstance(t, TFn):
        out = {t.f}
        for a in t.args:
            out |= t_symbols(a)
        return out
    return set()


# ---------------------------------------------------------------- formulas
@dataclass(frozen=True)
class Atom:
    p: str
    args: Tuple
    tag: Optional[int] = field(default=None, compare=False, hash=False)

    def __repr__(self):
        return f"{self.p}({', '.join(map(repr, self.args))})"


@dataclass(frozen=True)
class Bot:
    tag: Optional[int] = field(default=None, compare=False, hash=False)

    def __repr__(self):
        return "⊥"


@dataclass(frozen=True)
class Imp:
    a: object
    b: object

    def __repr__(self):
        return f"({self.a!r} → {self.b!r})"


@dataclass(frozen=True)
class And:
    a: object
    b: object

    def __repr__(self):
        return f"({self.a!r} ∧ {self.b!r})"


@dataclass(frozen=True)
class Forall:
    x: str
    body: object

    def __repr__(self):
        return f"∀{self.x}.{self.body!r}"


@dataclass(frozen=True)
class Exists:
    x: str
    body: object

    def __repr__(self):
        return f"∃{self.x}.{self.body!r}"


def f_fv(F) -> set:
    if isinstance(F, Atom):
        out = set()
        for a in F.args:
            out |= t_fv(a)
        return out
    if isinstance(F, Bot):
        return set()
    if isinstance(F, (Imp, And)):
        return f_fv(F.a) | f_fv(F.b)
    return f_fv(F.body) - {F.x}


def f_subst(F, x: str, s):
    """capture-avoiding substitution of term s for variable x; keeps tags"""
    if isinstance(F, Atom):
        return Atom(F.p, tuple(t_subst(a, x, s) for a in F.args), F.tag)
    if isinstance(F, Bot):
        return F
    if isinstance(F, Imp):
        return Imp(f_subst(F.a, x, s), f_subst(F.b, x, s))
    if isinstance(F, And):
        return And(f_subst(F.a, x, s), f_subst(F.b, x, s))
    if F.x == x:
        return F
    y, body = F.x, F.body
    if y in t_fv(s):
        z = fresh(y)
        body = f_subst(body, y, TVar(z))
        y = z
    return type(F)(y, f_subst(body, x, s))


def f_symbols(F) -> set:
    if isinstance(F, Atom):
        out = {F.p}
        for a in F.args:
            out |= t_symbols(a)
        return out
    if isinstance(F, Bot):
        return set()
    if isinstance(F, (Imp, And)):
        return f_symbols(F.a) | f_symbols(F.b)
    return f_symbols(F.body)


def f_alpha_eq(F, G, env=None) -> bool:
    return _unify(F, G, env or {}, None)


def _targs_eq(a, b, env) -> bool:
    if isinstance(a, TVar) and isinstance(b, TVar):
        return env.get(a.name, a.name) == b.name
    if isinstance(a, TNum) and isinstance(b, TNum):
        return a.n == b.n
    if isinstance(a, TFn) and isinstance(b, TFn):
        return a.f == b.f and len(a.args) == len(b.args) and all(
            _targs_eq(x, y, env) for x, y in zip(a.args, b.args))
    return False


def _unify(F, G, env, uf) -> bool:
    """alpha-equality; if uf given, merge tags of corresponding atoms"""
    if isinstance(F, Atom) and isinstance(G, Atom):
        ok = F.p == G.p and len(F.args) == len(G.args) and all(
            _targs_eq(a, b, env) for a, b in zip(F.args, G.args))
        if ok and uf is not None and F.tag is not None and G.tag is not None:
            uf.union(F.tag, G.tag)
        return ok
    if isinstance(F, Bot) and isinstance(G, Bot):
        if uf is not None and F.tag is not None and G.tag is not None:
            uf.union(F.tag, G.tag)
        return True
    if type(F) is not type(G):
        return False
    if isinstance(F, (Imp, And)):
        return _unify(F.a, G.a, env, uf) and _unify(F.b, G.b, env, uf)
    env2 = dict(env)
    env2[F.x] = G.x
    return _unify(F.body, G.body, env2, uf)


# ---------------------------------------------------------------- proof terms
@dataclass(frozen=True)
class Var:
    h: str


@dataclass(frozen=True)
class Const:
    name: str


@dataclass(frozen=True)
class Lam:
    h: str
    ann: object
    body: object


@dataclass(frozen=True)
class App:
    f: object
    a: object


@dataclass(frozen=True)
class TLam:
    x: str
    body: object


@dataclass(frozen=True)
class TApp:
    f: object
    t: object


@dataclass(frozen=True)
class Pair:
    a: object
    b: object


@dataclass(frozen=True)
class Fst:
    m: object


@dataclass(frozen=True)
class Snd:
    m: object


@dataclass(frozen=True)
class Pack:
    t: object
    m: object
    ann: object  # the existential formula proved


@dataclass(frozen=True)
class Unpack:
    m: object
    x: str
    h: str
    body: object


@dataclass(frozen=True)
class Abort:
    m: object
    ann: object


@dataclass(frozen=True)
class Let:
    h: str
    m: object
    body: object


# ---- free variables
def p_fv(M) -> set:
    """free proof variables"""
    if isinstance(M, Var):
        return {M.h}
    if isinstance(M, Const):
        return set()
    if isinstance(M, Lam):
        return p_fv(M.body) - {M.h}
    if isinstance(M, App):
        return p_fv(M.f) | p_fv(M.a)
    if isinstance(M, TLam):
        return p_fv(M.body)
    if isinstance(M, TApp):
        return p_fv(M.f)
    if isinstance(M, Pair):
        return p_fv(M.a) | p_fv(M.b)
    if isinstance(M, (Fst, Snd)):
        return p_fv(M.m)
    if isinstance(M, Pack):
        return p_fv(M.m)
    if isinstance(M, Unpack):
        return p_fv(M.m) | (p_fv(M.body) - {M.h})
    if isinstance(M, Abort):
        return p_fv(M.m)
    if isinstance(M, Let):
        return p_fv(M.m) | (p_fv(M.body) - {M.h})
    raise TypeError(M)


def pt_fv(M) -> set:
    """free term variables of a proof term (incl. annotations)"""
    if isinstance(M, (Var, Const)):
        return set()
    if isinstance(M, Lam):
        return f_fv(M.ann) | pt_fv(M.body)
    if isinstance(M, App):
        return pt_fv(M.f) | pt_fv(M.a)
    if isinstance(M, TLam):
        return pt_fv(M.body) - {M.x}
    if isinstance(M, TApp):
        return pt_fv(M.f) | t_fv(M.t)
    if isinstance(M, Pair):
        return pt_fv(M.a) | pt_fv(M.b)
    if isinstance(M, (Fst, Snd)):
        return pt_fv(M.m)
    if isinstance(M, Pack):
        return t_fv(M.t) | pt_fv(M.m) | f_fv(M.ann)
    if isinstance(M, Unpack):
        return pt_fv(M.m) | (pt_fv(M.body) - {M.x})
    if isinstance(M, Abort):
        return pt_fv(M.m) | f_fv(M.ann)
    if isinstance(M, Let):
        return pt_fv(M.m) | pt_fv(M.body)
    raise TypeError(M)


# ---- term substitution into proof terms
def pt_tsubst(M, x: str, s):
    fvs = t_fv(s)
    if isinstance(M, (Var, Const)):
        return M
    if isinstance(M, Lam):
        return Lam(M.h, f_subst(M.ann, x, s), pt_tsubst(M.body, x, s))
    if isinstance(M, App):
        return App(pt_tsubst(M.f, x, s), pt_tsubst(M.a, x, s))
    if isinstance(M, TLam):
        if M.x == x:
            return M
        y, body = M.x, M.body
        if y in fvs:
            z = fresh(y)
            body = pt_tsubst(body, y, TVar(z))
            y = z
        return TLam(y, pt_tsubst(body, x, s))
    if isinstance(M, TApp):
        return TApp(pt_tsubst(M.f, x, s), t_subst(M.t, x, s))
    if isinstance(M, Pair):
        return Pair(pt_tsubst(M.a, x, s), pt_tsubst(M.b, x, s))
    if isinstance(M, Fst):
        return Fst(pt_tsubst(M.m, x, s))
    if isinstance(M, Snd):
        return Snd(pt_tsubst(M.m, x, s))
    if isinstance(M, Pack):
        return Pack(t_subst(M.t, x, s), pt_tsubst(M.m, x, s), f_subst(M.ann, x, s))
    if isinstance(M, Unpack):
        m2 = pt_tsubst(M.m, x, s)
        if M.x == x:
            return Unpack(m2, M.x, M.h, M.body)
        y, body = M.x, M.body
        if y in fvs:
            z = fresh(y)
            body = pt_tsubst(body, y, TVar(z))
            y = z
        return Unpack(m2, y, M.h, pt_tsubst(body, x, s))
    if isinstance(M, Abort):
        return Abort(pt_tsubst(M.m, x, s), f_subst(M.ann, x, s))
    if isinstance(M, Let):
        return Let(M.h, pt_tsubst(M.m, x, s), pt_tsubst(M.body, x, s))
    raise TypeError(M)


# ---- proof substitution
def p_subst(M, h: str, N):
    fvp, fvt = p_fv(N), pt_fv(N)

    def go(M):
        if isinstance(M, Var):
            return N if M.h == h else M
        if isinstance(M, Const):
            return M
        if isinstance(M, Lam):
            if M.h == h:
                return M
            b, body = M.h, M.body
            if b in fvp:
                z = fresh(b)
                body = p_subst(body, b, Var(z))
                b = z
            return Lam(b, M.ann, go(body))
        if isinstance(M, App):
            return App(go(M.f), go(M.a))
        if isinstance(M, TLam):
            y, body = M.x, M.body
            if y in fvt:
                z = fresh(y)
                body = pt_tsubst(body, y, TVar(z))
                y = z
            return TLam(y, go(body))
        if isinstance(M, TApp):
            return TApp(go(M.f), M.t)
        if isinstance(M, Pair):
            return Pair(go(M.a), go(M.b))
        if isinstance(M, Fst):
            return Fst(go(M.m))
        if isinstance(M, Snd):
            return Snd(go(M.m))
        if isinstance(M, Pack):
            return Pack(M.t, go(M.m), M.ann)
        if isinstance(M, (Unpack, Let)):
            m2 = go(M.m)
            body, b = M.body, M.h
            y = M.x if isinstance(M, Unpack) else None
            if y is not None and y in fvt:
                z = fresh(y)
                body = pt_tsubst(body, y, TVar(z))
                y = z
            if b == h:
                return Unpack(m2, y, b, body) if isinstance(M, Unpack) else Let(b, m2, body)
            if b in fvp:
                z = fresh(b)
                body = p_subst(body, b, Var(z))
                b = z
            body = go(body)
            return Unpack(m2, y, b, body) if isinstance(M, Unpack) else Let(b, m2, body)
        if isinstance(M, Abort):
            return Abort(go(M.m), M.ann)
        raise TypeError(M)

    return go(M)


# ---------------------------------------------------------------- union-find
class UF:
    def __init__(self):
        self.parent: Dict[int, int] = {}
        self.label: Dict[int, tuple] = {}
        self._n = itertools.count()

    def new(self, label) -> int:
        i = next(self._n)
        self.parent[i] = i
        self.label[i] = label
        return i

    def find(self, i):
        while self.parent[i] != i:
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def union(self, i, j):
        ri, rj = self.find(i), self.find(j)
        if ri != rj:
            self.parent[ri] = rj

    def classes(self):
        out: Dict[int, set] = {}
        for i in self.parent:
            out.setdefault(self.find(i), set()).add(i)
        return list(out.values())


def tag_copy(F, uf: UF, labeler, path=""):
    if isinstance(F, Atom):
        return Atom(F.p, F.args, uf.new(labeler(path)))
    if isinstance(F, Bot):
        return Bot(uf.new(labeler(path)))
    if isinstance(F, Imp):
        return Imp(tag_copy(F.a, uf, labeler, path + "L"), tag_copy(F.b, uf, labeler, path + "R"))
    if isinstance(F, And):
        return And(tag_copy(F.a, uf, labeler, path + "1"), tag_copy(F.b, uf, labeler, path + "2"))
    return type(F)(F.x, tag_copy(F.body, uf, labeler, path + "q"))


# ---------------------------------------------------------------- type checker
class TypeErrorProof(Exception):
    pass


class Checker:
    """Infers the formula proved by a proof term w.r.t. a lemma library.
    Records: flow tags (uf), lemma-constant occurrences."""

    def __init__(self, library):
        self.lib = library
        self.uf = UF()
        self.const_uses: List[str] = []

    def infer(self, M, ctx):
        if isinstance(M, Var):
            if M.h not in ctx:
                raise TypeErrorProof(f"unbound {M.h}")
            return ctx[M.h]
        if isinstance(M, Const):
            self.const_uses.append(M.name)
            occ = len(self.const_uses)
            return tag_copy(self.lib[M.name].formula, self.uf,
                            lambda p, n=M.name, o=occ: ("lemma", n, p, o))
        if isinstance(M, Lam):
            A = tag_copy(M.ann, self.uf, lambda p: ("annot", p))
            B = self.infer(M.body, {**ctx, M.h: A})
            return Imp(A, B)
        if isinstance(M, App):
            T = self.infer(M.f, ctx)
            if not isinstance(T, Imp):
                raise TypeErrorProof(f"apply non-implication {T}")
            U = self.infer(M.a, ctx)
            if not _unify(T.a, U, {}, self.uf):
                raise TypeErrorProof(f"argument mismatch:\n  expected {T.a}\n  got      {U}")
            return T.b
        if isinstance(M, TLam):
            for F in ctx.values():
                if M.x in f_fv(F):
                    raise TypeErrorProof(f"eigenvariable {M.x} occurs in context")
            return Forall(M.x, self.infer(M.body, ctx))
        if isinstance(M, TApp):
            T = self.infer(M.f, ctx)
            if not isinstance(T, Forall):
                raise TypeErrorProof(f"instantiate non-forall {T}")
            return f_subst(T.body, T.x, M.t)
        if isinstance(M, Pair):
            return And(self.infer(M.a, ctx), self.infer(M.b, ctx))
        if isinstance(M, (Fst, Snd)):
            T = self.infer(M.m, ctx)
            if not isinstance(T, And):
                raise TypeErrorProof(f"project non-conjunction {T}")
            return T.a if isinstance(M, Fst) else T.b
        if isinstance(M, Pack):
            E = tag_copy(M.ann, self.uf, lambda p: ("annot", p))
            if not isinstance(E, Exists):
                raise TypeErrorProof("pack annotation not existential")
            U = self.infer(M.m, ctx)
            if not _unify(f_subst(E.body, E.x, M.t), U, {}, self.uf):
                raise TypeErrorProof(f"pack mismatch {E} / {U}")
            return E
        if isinstance(M, Unpack):
            T = self.infer(M.m, ctx)
            if not isinstance(T, Exists):
                raise TypeErrorProof(f"unpack non-existential {T}")
            for F in list(ctx.values()) + [T]:
                if M.x in f_fv(F):
                    raise TypeErrorProof(f"eigenvariable {M.x} not fresh")
            B = self.infer(M.body, {**ctx, M.h: f_subst(T.body, T.x, TVar(M.x))})
            if M.x in f_fv(B):
                raise TypeErrorProof("eigenvariable escapes")
            return B
        if isinstance(M, Abort):
            T = self.infer(M.m, ctx)
            if not isinstance(T, Bot):
                raise TypeErrorProof("abort of non-bottom")
            return tag_copy(M.ann, self.uf, lambda p: ("annot", p))
        if isinstance(M, Let):
            A = self.infer(M.m, ctx)
            return self.infer(M.body, {**ctx, M.h: A})
        raise TypeError(M)

    def check(self, M, goal):
        G = tag_copy(goal, self.uf, lambda p: ("goal", p))
        T = self.infer(M, {})
        if not _unify(G, T, {}, self.uf):
            raise TypeErrorProof(f"proves\n  {T}\nnot\n  {goal}")
        return G


def check(M, goal, library) -> Checker:
    c = Checker(library)
    c.check(M, goal)
    return c


# ---------------------------------------------------------------- reduction
def head_step(M):
    """contract M if it is itself a redex; else None"""
    if isinstance(M, App) and isinstance(M.f, Lam):
        return p_subst(M.f.body, M.f.h, M.a), "beta"
    if isinstance(M, TApp) and isinstance(M.f, TLam):
        return pt_tsubst(M.f.body, M.f.x, M.t), "forall-beta"
    if isinstance(M, Fst) and isinstance(M.m, Pair):
        return M.m.a, "pair-beta"
    if isinstance(M, Snd) and isinstance(M.m, Pair):
        return M.m.b, "pair-beta"
    if isinstance(M, Unpack) and isinstance(M.m, Pack):
        body = pt_tsubst(M.body, M.x, M.m.t)
        return p_subst(body, M.h, M.m.m), "exists-beta"
    if isinstance(M, Let):
        return p_subst(M.body, M.h, M.m), "zeta"
    return None


def _children(M):
    """(field, child) pairs that are proof terms"""
    if isinstance(M, (Var, Const)):
        return []
    if isinstance(M, (Lam, TLam)):
        return [("body", M.body)]
    if isinstance(M, App):
        return [("f", M.f), ("a", M.a)]
    if isinstance(M, TApp):
        return [("f", M.f)]
    if isinstance(M, Pair):
        return [("a", M.a), ("b", M.b)]
    if isinstance(M, (Fst, Snd, Pack, Abort)):
        return [("m", M.m)]
    if isinstance(M, (Unpack, Let)):
        return [("m", M.m), ("body", M.body)]
    raise TypeError(M)


def _replace(M, fld, new):
    d = dict(M.__dict__)
    d[fld] = new
    return type(M)(**d)


def step_normal_order(M):
    r = head_step(M)
    if r is not None:
        return r
    for fld, ch in _children(M):
        r = step_normal_order(ch)
        if r is not None:
            return _replace(M, fld, r[0]), r[1]
    return None


def normalize(M, max_steps=100000):
    steps, kinds = 0, {}
    while True:
        r = step_normal_order(M)
        if r is None:
            return M, steps, kinds
        M, k = r
        steps += 1
        kinds[k] = kinds.get(k, 0) + 1
        if steps > max_steps:
            raise RuntimeError("normalisation did not terminate")


def all_reducts(M):
    out = []
    r = head_step(M)
    if r is not None:
        out.append(r[0])
    for fld, ch in _children(M):
        for c in all_reducts(ch):
            out.append(_replace(M, fld, c))
    return out


# ---------------------------------------------------------------- canonical forms
def canonical(M):
    """alpha-canonical renaming: binders renamed p0,p1,... / x0,x1,... in
    pre-order; returns a new term (equal terms <=> alpha-equivalent)."""
    cp, ct = itertools.count(), itertools.count()

    def go(M, pe, te):
        if isinstance(M, Var):
            return Var(pe.get(M.h, M.h))
        if isinstance(M, Const):
            return M
        if isinstance(M, Lam):
            n = f"p{next(cp)}"
            return Lam(n, ren_f(M.ann, te), go(M.body, {**pe, M.h: n}, te))
        if isinstance(M, App):
            return App(go(M.f, pe, te), go(M.a, pe, te))
        if isinstance(M, TLam):
            n = f"x{next(ct)}"
            return TLam(n, go(M.body, pe, {**te, M.x: n}))
        if isinstance(M, TApp):
            return TApp(go(M.f, pe, te), ren_t(M.t, te))
        if isinstance(M, Pair):
            return Pair(go(M.a, pe, te), go(M.b, pe, te))
        if isinstance(M, Fst):
            return Fst(go(M.m, pe, te))
        if isinstance(M, Snd):
            return Snd(go(M.m, pe, te))
        if isinstance(M, Pack):
            return Pack(ren_t(M.t, te), go(M.m, pe, te), ren_f(M.ann, te))
        if isinstance(M, Unpack):
            m2 = go(M.m, pe, te)
            nx, nh = f"x{next(ct)}", f"p{next(cp)}"
            return Unpack(m2, nx, nh, go(M.body, {**pe, M.h: nh}, {**te, M.x: nx}))
        if isinstance(M, Abort):
            return Abort(go(M.m, pe, te), ren_f(M.ann, te))
        if isinstance(M, Let):
            m2 = go(M.m, pe, te)
            nh = f"p{next(cp)}"
            return Let(nh, m2, go(M.body, {**pe, M.h: nh}, te))
        raise TypeError(M)

    def ren_t(t, te):
        if isinstance(t, TVar):
            return TVar(te.get(t.name, t.name))
        if isinstance(t, TNum):
            return t
        return TFn(t.f, tuple(ren_t(a, te) for a in t.args))

    def ren_f(F, te):
        # bound formula variables canonicalised by depth
        def g(F, te, d):
            if isinstance(F, Atom):
                return Atom(F.p, tuple(ren_t(a, te) for a in F.args))
            if isinstance(F, Bot):
                return Bot()
            if isinstance(F, Imp):
                return Imp(g(F.a, te, d), g(F.b, te, d))
            if isinstance(F, And):
                return And(g(F.a, te, d), g(F.b, te, d))
            n = f"b{d}"
            return type(F)(n, g(F.body, {**te, F.x: n}, d + 1))
        return g(F, te, 0)

    return go(M, {}, {})


def key(M) -> str:
    return repr(canonical(M))


# ---------------------------------------------------------------- tree views
def term_tree(t):
    if isinstance(t, TVar):
        return ("tv:" + t.name, [])
    if isinstance(t, TNum):
        return ("num:" + str(t.n), [])
    return ("fn:" + t.f, [term_tree(a) for a in t.args])


def proof_tree(M):
    """Curry-style tree (annotations erased; names kept in labels)."""
    if isinstance(M, Var):
        return ("var:" + M.h, [])
    if isinstance(M, Const):
        return ("const:" + M.name, [])
    if isinstance(M, Lam):
        return ("lam:" + M.h, [proof_tree(M.body)])
    if isinstance(M, App):
        return ("app", [proof_tree(M.f), proof_tree(M.a)])
    if isinstance(M, TLam):
        return ("tlam:" + M.x, [proof_tree(M.body)])
    if isinstance(M, TApp):
        return ("tapp", [proof_tree(M.f), term_tree(M.t)])
    if isinstance(M, Pair):
        return ("pair", [proof_tree(M.a), proof_tree(M.b)])
    if isinstance(M, Fst):
        return ("fst", [proof_tree(M.m)])
    if isinstance(M, Snd):
        return ("snd", [proof_tree(M.m)])
    if isinstance(M, Pack):
        return ("pack", [term_tree(M.t), proof_tree(M.m)])
    if isinstance(M, Unpack):
        return (f"unpack:{M.x}:{M.h}", [proof_tree(M.m), proof_tree(M.body)])
    if isinstance(M, Abort):
        return ("abort", [proof_tree(M.m)])
    if isinstance(M, Let):
        return ("let:" + M.h, [proof_tree(M.m), proof_tree(M.body)])
    raise TypeError(M)


def tree_size(T) -> int:
    return 1 + sum(tree_size(c) for c in T[1])


def rule_profile(M) -> Dict[str, int]:
    """multiset of inference rules (constructor kinds) used"""
    out: Dict[str, int] = {}

    def go(M):
        k = type(M).__name__
        out[k] = out.get(k, 0) + 1
        for _, ch in _children(M):
            go(ch)
    go(M)
    return out


def const_names(M) -> List[str]:
    out = []

    def go(M):
        if isinstance(M, Const):
            out.append(M.name)
        for _, ch in _children(M):
            go(ch)
    go(M)
    return out


def term_symbols_in_proof(M) -> set:
    out = set()

    def go(M):
        if isinstance(M, TApp):
            out.update(t_symbols(M.t))
        if isinstance(M, Pack):
            out.update(t_symbols(M.t))
            out.update(f_symbols(M.ann))
        if isinstance(M, (Lam, Abort)):
            out.update(f_symbols(M.ann))
        for _, ch in _children(M):
            go(ch)
    go(M)
    return out


def serialize(M) -> str:
    """compact, alpha-canonical, annotation-free serialisation"""
    def s(T):
        lab, ch = T
        return lab if not ch else lab + "(" + ",".join(s(c) for c in ch) + ")"
    return s(proof_tree(canonical(M)))
