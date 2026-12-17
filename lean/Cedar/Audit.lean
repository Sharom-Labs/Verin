module

import all Cedar.MustFail
import all Cedar.MustFail.Elementary
import all Cedar.Rules.Arithmetic
import all Cedar.Rules.Domains
import all Cedar.Rules.Powers
import all Cedar.Rules.Products
import all Cedar.Rules.Membership
import all Cedar.Rules.Facts
import all Cedar.Rules.Assumptions
import all Cedar.Rules.Elementary
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! The same transitive query as `#print axioms`, applied to every exported
    rule and counterexample. Import all so opaque proof bodies are visible;
    add each new rule module above, not individual declarations. -/
open Lean Elab Command

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if !(`Cedar).isPrefixOf mod then continue
    for info in data.constants do
      if info.isAxiom then throwError "Cedar declares an axiom: {info.name}"
      if info.isTheorem then names := names.push info.name
  let mut rules : Nat := 0
  let mut counterexamples : Nat := 0
  for name in names.qsort Name.lt do
    let dependencies ← collectAxioms name
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "{name} depends on forbidden axiom {dependency}"
    logInfo m!"{name}: {dependencies}"
    if name.getPrefix == `Cedar.Rules then rules := rules + 1
    if name.getPrefix == `Cedar.MustFail then counterexamples := counterexamples + 1
  if rules == 0 || counterexamples == 0 then throwError "Incomplete Cedar audit imports"
  logInfo m!"Checked {rules} rules and {counterexamples} counterexamples"
