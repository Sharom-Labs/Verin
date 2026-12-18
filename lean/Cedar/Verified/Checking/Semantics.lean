module
public import Cedar.Verified.Checking.Power
public import Cedar.Verified.Translation.Semantics

/-! Partial source semantics for the checker tree. Arithmetic is strict;
    branch selection is not. A guard comparison with a missing side is false,
    whereas a missing side in a piecewise test is a domain failure. -/
@[expose] public noncomputable section
open Aeneas Std cedar_arithmetic rational cedar_checking.core.gaussian
open cedar_checking.core.closed
namespace Cedar.Verified.Checking
open scoped ComplexOrder
local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Environment extends Translation.Env where
  atom : Usize → Option ℂ

inductive Meaning where
  | number (z : ℂ)
  | test (p : Prop)
  | undefined

def numeric : Meaning → Option ℂ
  | .number z => some z
  | _ => none

def relation : Comparison → ℂ → ℂ → Prop
  | .Equal => Translation.relation .Equal
  | .NotEqual => Translation.relation .NotEqual
  | .Less => Translation.relation .Less
  | .LessEqual => Translation.relation .LessEqual

def interpret (op : Op) (x y : ℂ) : Meaning :=
  match op with
  | .Add => .number (x+y)
  | .Multiply => .number (x*y)
  | .Power _ => if Cedar.Rules.PowerDefined x y then .number (x ^ y) else .undefined
  | .Compare r _ => .test (relation r x y)

def absent : Op → Meaning
  | .Compare _ false => .test False
  | _ => .undefined

def combine (op : Op) (a b : Meaning) : Meaning :=
  match a, b with
  | .number x, .number y => interpret op x y
  | _, _ => absent op

def source (env : Environment) : ClosedKind → Meaning
  | .Literal i => .number (env.literal i)
  | .Atom i => match env.atom i with | some z => .number z | none => .undefined
  | .Undefined => .undefined
  | .Boolean b => .test (b = true)
  | .Binary op a b => combine op (source env a) (source env b)
  | .Select c a b => match source env c with
    | .test p => if p then source env a else source env b
    | _ => .undefined

def sourceDenotation (env : Environment) (e : ClosedKind) := numeric (source env e)

def Sound (m : Meaning) : Exact → Prop
  | .Number x => Canonical x ∧ m = .number (denote x)
  | .Boolean b => m = .test (b = true)
  | .Undefined => m = .undefined
  | .Unknown => True

def Table (env : Environment) (lits : Aeneas.Std.Slice Rational) :=
  ∀ (i : Usize) (h : i.val < lits.val.length),
    Normal lits.val[i.val] ∧ ratValue lits.val[i.val] = env.literal i

def Proposed : Op → Prop
  | .Power root => ∀ r ∈ root, Normal r
  | _ => True

def Valid : ClosedKind → Prop
  | .Binary op a b => Proposed op ∧ Valid a ∧ Valid b
  | .Select c a b => Valid c ∧ Valid a ∧ Valid b
  | _ => True
