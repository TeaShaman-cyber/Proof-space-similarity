/-
Exporter: turns every registered proof into data for the Python analysis.

For each proof constant it records
  * `raw`     – the elaborated proof term as a Curry-style S-expression
                (implicit / instance arguments and binder types erased,
                 bound variables as de Bruijn indices, so α-invariant);
  * `nf`      – the same after δ-unfolding *proof-local* constants
                (everything under the `PD` / `ProofDist` roots) and
                β-, ζ- (let / have) and projection-of-constructor reduction;
  * `steps`   – the number of such reduction steps;
  * constants occurring in the normal form (with kind, module, class flag);
  * axioms (`#print axioms`), binder-type heads, and
  * the transitive dependency closure in the Mathlib environment.

Run with  `lake env lean ProofDist/RunExport.lean`.
-/
import Lean

open Lean Meta

namespace PD.Export

structure Entry where
  thm   : String
  label : String
  const : Name
  role  : String

/-- The proofs analysed.  Roles: base, same, finer, alpha, similar, dissimilar. -/
def registry : List Entry := [
  ⟨"primes", "E",      `PD.Primes.E,      "base"⟩,
  ⟨"primes", "E'",     `PD.Primes.E',     "same"⟩,
  ⟨"primes", "E+",     `PD.Primes.Eplus,  "finer"⟩,
  ⟨"primes", "Eα",     `PD.Primes.Ealpha, "alpha"⟩,
  ⟨"primes", "M",      `PD.Primes.M,      "similar"⟩,
  ⟨"primes", "G",      `PD.Primes.G,      "similar"⟩,
  ⟨"primes", "F",      `PD.Primes.F,      "dissimilar"⟩,
  ⟨"primes", "Eu",     `PD.Primes.Eu,     "dissimilar"⟩,
  ⟨"sqrt2",  "P",      `PD.Sqrt2.P,       "base"⟩,
  ⟨"sqrt2",  "P'",     `PD.Sqrt2.P',      "same"⟩,
  ⟨"sqrt2",  "P+",     `PD.Sqrt2.Pplus,   "finer"⟩,
  ⟨"sqrt2",  "Pα",     `PD.Sqrt2.Palpha,  "alpha"⟩,
  ⟨"sqrt2",  "T",      `PD.Sqrt2.T,       "similar"⟩,
  ⟨"sqrt2",  "V",      `PD.Sqrt2.V,       "similar"⟩,
  ⟨"sqrt2",  "R",      `PD.Sqrt2.R,       "dissimilar"⟩,
  ⟨"gauss",  "I",      `PD.Gauss.I,       "base"⟩,
  ⟨"gauss",  "I'",     `PD.Gauss.I',      "same"⟩,
  ⟨"gauss",  "I+",     `PD.Gauss.Iplus,   "finer"⟩,
  ⟨"gauss",  "Iα",     `PD.Gauss.Ialpha,  "alpha"⟩,
  ⟨"gauss",  "Gp",     `PD.Gauss.Gp,      "similar"⟩,
  ⟨"gauss",  "H",      `PD.Gauss.H,       "dissimilar"⟩,
  ⟨"gauss",  "B",      `PD.Gauss.B,       "dissimilar"⟩
]

/-- Constants belonging to this project (inlined by the normaliser,
excluded from the Mathlib dependency closure). -/
def isLocalName (n : Name) : Bool :=
  let u := privateToUserName n
  u.getRoot == `PD || u.getRoot == `ProofDist

/-! ### Curry-style S-expressions -/

def sanitize (s : String) : String :=
  s.map fun c => if c == ' ' || c == '(' || c == ')' || c == '\n' then '_' else c

partial def binderInfos : Expr → List BinderInfo
  | .forallE _ _ b bi => bi :: binderInfos b
  | .mdata _ b => binderInfos b
  | _ => []

partial def sexpr (env : Environment) (e : Expr) : String :=
  match e with
  | .bvar i => s!"b{i}"
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort _ => "sort"
  | .lit (.natVal n) => s!"n{n}"
  | .lit (.strVal _) => "str"
  | .const n _ => s!"c:{sanitize n.toString}"
  | .mdata _ b => sexpr env b
  | .proj s i b => s!"(proj:{sanitize s.toString}.{i} {sexpr env b})"
  | .lam _ _ b _ => s!"(lam {sexpr env b})"
  | .forallE _ t b _ => s!"(pi {sexpr env t} {sexpr env b})"
  | .letE _ _ v b _ => s!"(let {sexpr env v} {sexpr env b})"
  | .app .. => Id.run do
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n _ =>
      let bis := match env.find? n with
        | some ci => binderInfos ci.type
        | none => []
      let mut parts : Array String := #[s!"c:{sanitize n.toString}"]
      for i in [0:args.size] do
        if (bis.getD i BinderInfo.default).isExplicit then
          parts := parts.push (sexpr env args[i]!)
      if parts.size == 1 then
        return parts[0]!
      return "(" ++ " ".intercalate parts.toList ++ ")"
    | _ =>
      let parts := #["app", sexpr env f] ++ args.map (sexpr env)
      return "(" ++ " ".intercalate parts.toList ++ ")"

/-! ### Normaliser: δ(local) β ζ ι(proj) -/

structure NState where
  steps : Nat := 0
  fuel : Nat := 2000000
  truncated : Bool := false

abbrev NM := StateT NState MetaM

def tick : NM Unit := modify fun s => { s with steps := s.steps + 1 }

partial def norm (e : Expr) : NM Expr := do
  let s ← get
  if s.fuel == 0 then
    modify fun s => { s with truncated := true }
    return e
  set { s with fuel := s.fuel - 1 }
  match e with
  | .mdata _ b => norm b
  | .lam n t b bi => return .lam n t (← norm b) bi
  | .letE _ _ v b _ =>
    tick
    norm (b.instantiate1 v)
  | .const n ls =>
    if isLocalName n then
      match (← getEnv).find? n with
      | some ci =>
        match ci.value? (allowOpaque := true) with
        | some v =>
          tick
          norm (v.instantiateLevelParams ci.levelParams ls)
        | none => return e
      | none => return e
    else
      return e
  | .proj sn i b =>
    let b' ← norm b
    match b'.getAppFn with
    | .const cn _ =>
      match (← getEnv).find? cn with
      | some (.ctorInfo ci) =>
        let args := b'.getAppArgs
        if ci.numParams + i < args.size then
          tick
          norm args[ci.numParams + i]!
        else
          return .proj sn i b'
      | _ => return .proj sn i b'
    | _ => return .proj sn i b'
  | .app .. =>
    -- `have` may elaborate to `letFun v (fun x => b)`
    if e.isAppOfArity `letFun 4 then
      tick
      return ← norm (e.appArg!.beta #[e.appFn!.appArg!])
    let f ← norm e.getAppFn
    let args ← e.getAppArgs.mapM norm
    if f.isLambda then
      tick
      norm (f.beta args)
    else
      return mkAppN f args
  | _ => return e

/-! ### Constants, binder heads, closure -/

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

partial def binderHeads (e : Expr) (acc : Array String) : Array String :=
  match e with
  | .lam _ t b _ =>
    let h := match t.getAppFn with
      | .const n _ => n.toString
      | .sort _ => "Sort"
      | .forallE .. => "Pi"
      | _ => "other"
    binderHeads b (binderHeads t (acc.push h))
  | .app f a => binderHeads a (binderHeads f acc)
  | .letE _ t v b _ => binderHeads b (binderHeads v (binderHeads t acc))
  | .mdata _ b => binderHeads b acc
  | .proj _ _ b => binderHeads b acc
  | .forallE _ t b _ => binderHeads b (binderHeads t acc)
  | _ => acc

def constDeps (ci : ConstantInfo) : Array Name :=
  let s := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => s ++ d.value.getUsedConstants
  | .thmInfo t => s ++ t.value.getUsedConstants
  | .opaqueInfo o => s ++ o.value.getUsedConstants
  | .inductInfo i => s ++ i.ctors.toArray
  | .ctorInfo c => s.push c.induct
  | .recInfo r => s ++ r.all.toArray
  | _ => s

structure Closure where
  deps : Std.HashMap Name (Array Name) := {}

def closureOf (roots : Array Name) : StateT Closure MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots.filter (fun n => !isLocalName n)
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    out := out.push n
    let ds ← match (← get).deps.get? n with
      | some ds => pure ds
      | none => do
        let ds := match env.find? n with
          | some ci => (constDeps ci).filter (fun m => !isLocalName m && m != n)
          | none => #[]
        modify fun c => { c with deps := c.deps.insert n ds }
        pure ds
    for m in ds do
      unless seen.contains m do stack := stack.push m
  return out

def moduleTable (env : Environment) : Std.HashMap Nat Name := Id.run do
  let mut hm : Std.HashMap Nat Name := {}
  for imp in env.header.moduleNames do
    hm := hm.insert ((env.getModuleIdx? imp).getD default) imp
  return hm

def moduleOf (env : Environment) (hm : Std.HashMap Nat Name) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => ((hm.get? i).getD .anonymous).toString
  | none => "ProofDist"

/-! ### Main -/

def run (outPath : System.FilePath) : MetaM Unit := do
  let env ← getEnv
  let hm := moduleTable env
  let mut proofs : Array (List (String × Json)) := #[]
  let mut clo : Closure := {}
  let mut allNodes : Std.HashSet Name := {}
  let mut closures : Array (Array Name) := #[]
  for ent in registry do
    let some ci := env.find? ent.const
      | throwError "missing constant {ent.const}"
    let some val := ci.value? (allowOpaque := true)
      | throwError "no value for {ent.const}"
    let (nf, st) ← (norm val).run {}
    let consts := nf.getUsedConstants.filter (fun n => !isLocalName n)
    let constJson := consts.map fun n =>
      let info := env.find? n
      Json.mkObj [
        ("name", toJson n.toString),
        ("kind", toJson (info.map kindOf |>.getD "?")),
        ("module", toJson (moduleOf env hm n)),
        ("is_class", toJson (isClass env n))]
    let axioms ← collectAxioms ent.const
    let (cl, clo') ← (closureOf consts).run clo
    clo := clo'
    for n in cl do allNodes := allNodes.insert n
    closures := closures.push cl
    let typeStr := toString (← ppExpr ci.type)
    proofs := proofs.push [
      ("theorem", toJson ent.thm),
      ("label", toJson ent.label),
      ("const", toJson ent.const.toString),
      ("role", toJson ent.role),
      ("type", toJson typeStr),
      ("raw", toJson (sexpr env val)),
      ("nf", toJson (sexpr env nf)),
      ("steps", toJson st.steps),
      ("truncated", toJson st.truncated),
      ("consts", toJson constJson),
      ("axioms", toJson (axioms.map (·.toString))),
      ("binder_heads", toJson (binderHeads nf #[])),
      ("closure_size", toJson cl.size)]
    IO.println s!"exported {ent.const}: {cl.size} dependencies, {st.steps} reduction steps"
  -- global node table
  let nodes := allNodes.toArray
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:nodes.size] do idx := idx.insert nodes[i]! i
  let nodeJson := nodes.map fun n =>
    let ds := (clo.deps.get? n).getD #[]
    Json.mkObj [
      ("name", toJson n.toString),
      ("module", toJson (moduleOf env hm n)),
      ("kind", toJson ((env.find? n).map kindOf |>.getD "?")),
      ("deps", toJson (ds.filterMap idx.get?))]
  let proofs' : Array Json := (proofs.zip closures).map fun (p, cl) =>
    Json.mkObj (p ++ [("closure", toJson (cl.filterMap idx.get?))])
  -- proof-irrelevance check: every pair of proofs of a theorem is definitionally equal
  let mut irr : Array Json := #[]
  for a in registry do
    for b in registry do
      if a.thm == b.thm && a.label < b.label then
        let ok ← isDefEq (mkConst a.const) (mkConst b.const)
        irr := irr.push (Json.mkObj [("theorem", toJson a.thm), ("a", toJson a.label),
          ("b", toJson b.label), ("defeq", toJson ok)])
  let out := Json.mkObj [
    ("mathlib_note", toJson "see lakefile.toml for the pinned revision"),
    ("proofs", toJson proofs'),
    ("nodes", toJson nodeJson),
    ("proof_irrelevance", toJson irr)]
  if let some dir := outPath.parent then IO.FS.createDirAll dir
  IO.FS.writeFile outPath out.compress
  IO.println s!"wrote {outPath} ({nodes.size} closure nodes)"

end PD.Export
