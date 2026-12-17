/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import LeanDarkMatterDerivation

open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["LeanDarkMatterDerivation",
    "LeanDarkMatterDerivation.Base",
    "LeanDarkMatterDerivation.Bath",
    "LeanDarkMatterDerivation.Budget",
    "LeanDarkMatterDerivation.Clearance",
    "LeanDarkMatterDerivation.Coefficients",
    "LeanDarkMatterDerivation.Departure",
    "LeanDarkMatterDerivation.Energy",
    "LeanDarkMatterDerivation.Flow",
    "LeanDarkMatterDerivation.Jet",
    "LeanDarkMatterDerivation.Launch",
    "LeanDarkMatterDerivation.Ledger",
    "LeanDarkMatterDerivation.Memory",
    "LeanDarkMatterDerivation.Origin",
    "LeanDarkMatterDerivation.Passage",
    "LeanDarkMatterDerivation.Planes",
    "LeanDarkMatterDerivation.Return",
    "LeanDarkMatterDerivation.Scale",
    "LeanDarkMatterDerivation.Share",
    "LeanDarkMatterDerivation.Signs",
    "LeanDarkMatterDerivation.Transport",
    "LeanDarkMatterDerivation.Wake",
    "LeanDarkMatterDerivation.Witness"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"LeanDarkMatterDerivation_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "LeanDarkMatterDerivation_ENVIRONMENT_AUDIT_PASS"

#print axioms Dent.passage_and_cost
#print axioms Dent.balance
#print axioms Dent.bath_step
#print axioms Dent.bath_dent
#print axioms Dent.accumulated
#print axioms Dent.bare_rebound
#print axioms Dent.no_quiet_exit
#print axioms Dent.Late.commute
#print axioms Dent.Late.weak_step
#print axioms Dent.Late.projected
#print axioms Dent.Late.simultaneous
#print axioms Dent.Late.later_departure
#print axioms Dent.Late.memory_after_departure
