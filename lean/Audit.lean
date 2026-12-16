import Lean
import MinkowskiBilliardLean
open MinkowskiBilliard
#check main_theorems
#check all_dimensions
#print axioms main_theorems
#print axioms all_dimensions
#check V3.theorem_1
#check V3.theorem_2i
#check V3.theorem_2ii
#check V3.linear_convex_period
#check V3.theorem_2iii
#print axioms V3.theorem_1
#print axioms V3.theorem_2i
#print axioms V3.theorem_2ii
#print axioms V3.linear_convex_period
#print axioms V3.theorem_2iii
example : V3.Theorem1 := V3.theorem_1
example : V3.Theorem2i := V3.theorem_2i
example : V3.Theorem2ii := V3.theorem_2ii
example : V3.Theorem2iii := V3.theorem_2iii

example : Thm1a ∧ Thm1b ∧ Thm1c ∧ Thm1d := main_theorems
example : V3.Theorem2 := V3.theorem_2
example : V3.Theorem1 ∧ V3.Theorem2 := V3.existence_theorems
#print axioms theorem_1a
#print axioms theorem_1b
#print axioms theorem_1c
#print axioms theorem_1d
#print axioms V3.theorem_2
#print axioms V3.existence_theorems
#print axioms V3.convex_targets
#print axioms V3.exactOrder_of_one_chart
#print axioms V3.hypersurfaces_of_finite_order
#print axioms V3.obstruction_of_orderLE
#print axioms V3.nonflat_null
#print axioms V3.exists_flat_return
#print axioms V3.uniform_iff_no_sequence
#print axioms V3.sharp_of_one_chart
#print axioms V3.Propagates.velocity
#print axioms V3.Propagates.action
#print axioms V3.family_period_ge_three
#print axioms V3.Planar.analytic_germs_of_jets
#print axioms V3.Planar.GermRigidity.noArc

#print axioms V3.schur_jet
#print axioms V3.grazing_incompatible
#print axioms V3.nongrazing_incompatible
#print axioms V3.tilt_incompatible
#print axioms V3.dualUniform_of_transport
#print axioms V3.sharp_of_lower_jets
#print axioms V3.tangent_root_impossible
#print axioms V3.Ellipsoid.no_family
#print axioms V3.Planar.six_powers
#print axioms V3.Planar.determines_of_action
#print axioms V3.Planar.generic_of_jet_lists

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := #[``V3.Theorem1, ``V3.Theorem2, ``V3.Theorem3, ``V3.Corollary1,
    ``V3.Theorem4, ``V3.Theorem5]
  let mut direct := #[]
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut roots := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`MinkowskiBilliardLean).isPrefixOf modName then
      modules := modules + 1
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throwError "missing declaration {n}"
        if ci.isAxiom then throwError "project axiom {n}"
        total := total + 1
        for ax in ← Lean.collectAxioms n do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unapproved dependency {ax} in {n}"
        if ci.isTheorem then
          thms := thms + 1
          if ci.type.isConst && targets.contains ci.type.constName! then
            direct := direct.push (ci.type.getAppFn.constName!, n)
        if (`MinkowskiBilliard).isPrefixOf n && !n.isInternal then
          roots := roots.push n.toString
  for target in targets do
    let names := (direct.filter fun p => p.1 == target).map Prod.snd
    logInfo m!"Direct proofs of {target}: {names}"
  IO.FS.writeFile ".v3/modules.txt" (toString modules ++ "\n")
  IO.FS.writeFile ".v3/roots.txt" (String.intercalate "\n" roots.toList ++ "\n")
  logInfo m!"Audited {modules} modules, {total} declarations and {thms} theorem declarations, with {roots.size} named export roots."
