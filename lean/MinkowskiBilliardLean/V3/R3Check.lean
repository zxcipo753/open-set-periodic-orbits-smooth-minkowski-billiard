import Lean
import MinkowskiBilliardLean.V3.ReflectionJet
open MinkowskiBilliard.V3
open MinkowskiBilliard.V3.Triangle
#print axioms Tilt.spatial
#print axioms Tilt.spatial_full
#print axioms Isosceles.examples
#print axioms Isosceles.Arc.exact_three
#print axioms Isosceles.planar_sharp
#print axioms Isosceles.sharp_all
#print axioms Isosceles.final_iff
#print axioms Isosceles.equivalent
#print axioms Regular.exclude
#print axioms Regular.round_order
#print axioms Regular.round_obstruction
#print axioms Regular.angular_bounds
#print axioms Regular.remaining
#print axioms Regular.remaining_dual
#print axioms Regular.closing_jet
#print axioms Regular.reflection_jet

example : ∀ d : ℕ, 2 ≤ d → Sharp d := fun _ hd => Isosceles.sharp_all hd
example : ∀ d : ℕ, 3 ≤ d → (∃ ε : ℝ, 0 < ε ∧ Uniform d ε) ∧ Sharp d :=
  fun _ hd => Tilt.spatial_full hd
example : ∀ d : ℕ, 3 ≤ d → ∃ ε : ℝ, 0 < ε ∧ Uniform d ε ∧ DualUniform d ε :=
  fun _ hd => Tilt.spatial hd
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let selected := #[
    `MinkowskiBilliardLean.V3.AngularControl,
    `MinkowskiBilliardLean.V3.ClosingJet,
    `MinkowskiBilliardLean.V3.MovingAnnihilator,
    `MinkowskiBilliardLean.V3.MovingRays,
    `MinkowskiBilliardLean.V3.MovingSlope,
    `MinkowskiBilliardLean.V3.MovingSupport,
    `MinkowskiBilliardLean.V3.PlanarExamples,
    `MinkowskiBilliardLean.V3.PlanarSharp,
    `MinkowskiBilliardLean.V3.PlaneBoundary,
    `MinkowskiBilliardLean.V3.PlaneCompact,
    `MinkowskiBilliardLean.V3.PlaneJets,
    `MinkowskiBilliardLean.V3.PlaneLaw,
    `MinkowskiBilliardLean.V3.PlaneLengths,
    `MinkowskiBilliardLean.V3.PlaneLimits,
    `MinkowskiBilliardLean.V3.PlaneMismatch,
    `MinkowskiBilliardLean.V3.PlaneProjection,
    `MinkowskiBilliardLean.V3.PlaneRadii,
    `MinkowskiBilliardLean.V3.PlaneResponse,
    `MinkowskiBilliardLean.V3.PlaneRotation,
    `MinkowskiBilliardLean.V3.PlaneRound,
    `MinkowskiBilliardLean.V3.PlaneRun,
    `MinkowskiBilliardLean.V3.PlaneSchur,
    `MinkowskiBilliardLean.V3.PlaneSpin,
    `MinkowskiBilliardLean.V3.PlaneTrack,
    `MinkowskiBilliardLean.V3.ProjectionRatio,
    `MinkowskiBilliardLean.V3.ReflectedArc,
    `MinkowskiBilliardLean.V3.ReflectionJet,
    `MinkowskiBilliardLean.V3.ScalarThird,
    `MinkowskiBilliardLean.V3.SpatialUniform,
    `MinkowskiBilliardLean.V3.ThinArc,
    `MinkowskiBilliardLean.V3.ThinCancellation,
    `MinkowskiBilliardLean.V3.ThinContacts,
    `MinkowskiBilliardLean.V3.ThinFit,
    `MinkowskiBilliardLean.V3.ThinGlue,
    `MinkowskiBilliardLean.V3.ThinLengths,
    `MinkowskiBilliardLean.V3.ThinModel,
    `MinkowskiBilliardLean.V3.ThinMomentum,
    `MinkowskiBilliardLean.V3.ThinNorm,
    `MinkowskiBilliardLean.V3.ThinOrbit,
    `MinkowskiBilliardLean.V3.ThinPerimeter,
    `MinkowskiBilliardLean.V3.ThinQuartic,
    `MinkowskiBilliardLean.V3.ThinSymmetry,
    `MinkowskiBilliardLean.V3.ThinWallJet,
    `MinkowskiBilliardLean.V3.ThinWalls,
    `MinkowskiBilliardLean.V3.ThirdIdentities,
    `MinkowskiBilliardLean.V3.ThirdPolarization,
    `MinkowskiBilliardLean.V3.TiltContradiction,
    `MinkowskiBilliardLean.V3.TiltConvergence,
    `MinkowskiBilliardLean.V3.TiltDerivative,
    `MinkowskiBilliardLean.V3.TiltEquations,
    `MinkowskiBilliardLean.V3.TiltFamily,
    `MinkowskiBilliardLean.V3.TiltFrames,
    `MinkowskiBilliardLean.V3.TiltInverse,
    `MinkowskiBilliardLean.V3.TiltLifts,
    `MinkowskiBilliardLean.V3.TiltRound,
    `MinkowskiBilliardLean.V3.TiltShape,
    `MinkowskiBilliardLean.V3.TiltSide,
    `MinkowskiBilliardLean.V3.TiltSystem,
    `MinkowskiBilliardLean.V3.TiltTrack,
    `MinkowskiBilliardLean.V3.TiltTransfer,
    `MinkowskiBilliardLean.V3.TiltVelocity,
    `MinkowskiBilliardLean.V3.TrackMotion]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if selected.contains mod then
      modules := modules + 1
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throwError "Missing declaration {n}"
        if ci.isAxiom then throwError "Unexpected primitive {n}"
        for ax in ← Lean.collectAxioms n do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Dependency {ax} in {n}"
        declarations := declarations + 1
        if ci.isTheorem then proofs := proofs + 1
  unless modules == selected.size do throwError "Only {modules} modules found"
  logInfo m!"Checked {modules} selected modules, {declarations} declarations including {proofs} theorem declarations. All dependencies within the three standard axioms."
