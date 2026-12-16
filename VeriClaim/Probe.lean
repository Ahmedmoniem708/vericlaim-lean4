import Lean

/-!
# VeriClaim kernel probe

`#vericlaim_probe Foo.bar` reads the declaration `Foo.bar` from the Lean environment
(the statement the kernel actually checked, not the source text) and logs one line:

    VERICLAIM_JSON {...}

The JSON record holds:
* the elaborated signature and type, pretty-printed on one line;
* every axiom the proof term transitively depends on (the same list as `#print axioms`);
* the universally quantified variables, the hypotheses (Prop-valued binders) and any
  existential binders in front of the conclusion;
* the hypotheses and the conclusion as small expression trees (`+ - * / ^`, numerals,
  `= ≠ ≤ < ≥ >`, `¬ ∧ ∨ ↔ →`), which the Python auditor translates to Z3;
* the source line range of the declaration, used to attribute compiler warnings.

Anything the encoder does not understand becomes `{"opaque": "<pretty-printed>"}`, so the
Python side can tell "not encodable" apart from "encoded".
-/

open Lean Meta Elab Command

namespace VeriClaim.Probe

/-- Prefix that marks probe records in Lean's message stream. -/
def marker : String := "VERICLAIM_JSON"

/-- Pretty-print an expression on a single line. -/
def ppLine (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 100000

/-- Name of the head constant of a type, e.g. `Real`, `Nat`, `Int` (empty if none). -/
def headConst (ty : Expr) : MetaM String := do
  let ty := (← instantiateMVars ty).consumeMData
  return match ty.getAppFn.constName? with
    | some n => n.toString
    | none => ""

def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "instance"

def opaqueTerm (e : Expr) : MetaM Json := do
  return Json.mkObj [("opaque", toJson (← ppLine e))]

def node (op carrier : String) (args : Array Json) : Json :=
  Json.mkObj [("op", toJson op), ("carrier", toJson carrier), ("args", Json.arr args)]

/-- Encode an arithmetic term. -/
partial def encodeTerm (e : Expr) : MetaM Json := do
  let e := (← instantiateMVars e).consumeMData
  if e.isFVar then
    let decl ← e.fvarId!.getDecl
    return Json.mkObj [("var", toJson decl.userName.eraseMacroScopes.toString)]
  if let .lit (.natVal n) := e then
    return Json.mkObj [("num", toJson n), ("carrier", toJson "Nat")]
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[α, n, _]) =>
    match n.consumeMData with
    | .lit (.natVal v) => return Json.mkObj [("num", toJson v), ("carrier", toJson (← headConst α))]
    | _ => opaqueTerm e
  | (``HAdd.hAdd, #[α, _, _, _, a, b]) => return node "+" (← headConst α) #[← encodeTerm a, ← encodeTerm b]
  | (``HSub.hSub, #[α, _, _, _, a, b]) => return node "-" (← headConst α) #[← encodeTerm a, ← encodeTerm b]
  | (``HMul.hMul, #[α, _, _, _, a, b]) => return node "*" (← headConst α) #[← encodeTerm a, ← encodeTerm b]
  | (``HDiv.hDiv, #[α, _, _, _, a, b]) => return node "/" (← headConst α) #[← encodeTerm a, ← encodeTerm b]
  | (``HPow.hPow, #[α, _, _, _, a, b]) => return node "^" (← headConst α) #[← encodeTerm a, ← encodeTerm b]
  | (``Neg.neg, #[α, _, a]) => return node "neg" (← headConst α) #[← encodeTerm a]
  | _ => opaqueTerm e

/-- Encode a binary relation `a R b` over carrier `α`. -/
def encodeRel (op : String) (α a b : Expr) : MetaM Json := do
  return Json.mkObj [("rel", toJson op), ("carrier", toJson (← headConst α)),
    ("lhs", ← encodeTerm a), ("rhs", ← encodeTerm b)]

def logic (op : String) (args : Array Json) : Json :=
  Json.mkObj [("logic", toJson op), ("args", Json.arr args)]

/-- Encode a proposition. -/
partial def encodeProp (e : Expr) : MetaM Json := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFnArgs with
  | (``Eq, #[α, a, b]) => encodeRel "=" α a b
  | (``Ne, #[α, a, b]) => encodeRel "≠" α a b
  | (``LE.le, #[α, _, a, b]) => encodeRel "≤" α a b
  | (``LT.lt, #[α, _, a, b]) => encodeRel "<" α a b
  | (``GE.ge, #[α, _, a, b]) => encodeRel "≥" α a b
  | (``GT.gt, #[α, _, a, b]) => encodeRel ">" α a b
  | (``Not, #[p]) => return logic "¬" #[← encodeProp p]
  | (``And, #[p, q]) => return logic "∧" #[← encodeProp p, ← encodeProp q]
  | (``Or, #[p, q]) => return logic "∨" #[← encodeProp p, ← encodeProp q]
  | (``Iff, #[p, q]) => return logic "↔" #[← encodeProp p, ← encodeProp q]
  | (``True, #[]) => return Json.mkObj [("const", toJson true)]
  | (``False, #[]) => return Json.mkObj [("const", toJson false)]
  | _ =>
    match e with
    | .forallE _ d b _ =>
      if !b.hasLooseBVars && (← isProp d) then
        return logic "→" #[← encodeProp d, ← encodeProp b]
      else
        opaqueTerm e
    | _ => opaqueTerm e

/-- Describe a local binder. Returns `true` when it is a hypothesis (its type is a `Prop`). -/
def describeBinder (x : Expr) : MetaM (Bool × Json) := do
  let decl ← x.fvarId!.getDecl
  let ty ← instantiateMVars decl.type
  let base : List (String × Json) := [
    ("name", toJson decl.userName.eraseMacroScopes.toString),
    ("type", toJson (← ppLine ty)),
    ("binder", toJson (binderKind decl.binderInfo))]
  if (← isProp ty) then
    return (true, Json.mkObj (base ++ [("term", ← encodeProp ty)]))
  else
    return (false, Json.mkObj (base ++ [("type_const", toJson (← headConst ty))]))

/-- Open the leading `∃` binders of `e` as local declarations, then continue with `k`. -/
partial def peelExists (e : Expr) (acc : Array Expr) (k : Array Expr → Expr → MetaM Json) :
    MetaM Json := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFnArgs with
  | (``Exists, #[_, p]) =>
    match p.consumeMData with
    | .lam n t b bi => withLocalDecl n bi t fun x => peelExists (b.instantiate1 x) (acc.push x) k
    | _ => k acc e
  | _ => k acc e

/-- Build the JSON record for one declaration. -/
def probe (declName : Name) : MetaM Json := do
  let some info := (← getEnv).find? declName
    | return Json.mkObj [("theorem", toJson declName.toString), ("found", toJson false)]
  let kind : String := match info with
    | .thmInfo _ => "theorem"
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .opaqueInfo _ => "opaque"
    | _ => "other"
  let axioms ← collectAxioms declName
  let signature := (← PrettyPrinter.ppSignature declName).fmt.pretty 100000
  let typeStr ← ppLine info.type
  let (lineStart, lineEnd) := match ← findDeclarationRanges? declName with
    | some r => (r.range.pos.line, r.range.endPos.line)
    | none => (0, 0)
  forallTelescope info.type fun xs body => do
    let mut vars : Array Json := #[]
    let mut hyps : Array Json := #[]
    for x in xs do
      let (isHyp, j) ← describeBinder x
      if isHyp then hyps := hyps.push j else vars := vars.push j
    peelExists body #[] fun exs concl => do
      let mut exVars : Array Json := #[]
      for x in exs do
        let (_, j) ← describeBinder x
        exVars := exVars.push j
      return Json.mkObj [
        ("theorem", toJson declName.toString),
        ("found", toJson true),
        ("kind", toJson kind),
        ("signature", toJson signature),
        ("type", toJson typeStr),
        ("axioms", toJson (axioms.map (·.toString))),
        ("decl_line_start", toJson lineStart),
        ("decl_line_end", toJson lineEnd),
        ("universal_vars", Json.arr vars),
        ("hypotheses", Json.arr hyps),
        ("existential_vars", Json.arr exVars),
        ("conclusion", Json.mkObj [("pp", toJson (← ppLine concl)), ("term", ← encodeProp concl)])]

/-- `#vericlaim_probe Foo.bar` logs the probe record of the declaration `Foo.bar`. -/
elab "#vericlaim_probe " id:ident : command => do
  let record ← liftTermElabM (probe id.getId)
  logInfo m!"{marker} {record.compress}"

end VeriClaim.Probe
