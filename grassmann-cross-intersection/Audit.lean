module

-- Load private declarations too, including auxiliaries outside the public proof dependencies.
import all FT.Ball
import all FT.Base
import all FT.BaseEstimate
import all FT.BaseGeometry
import all FT.BaseNorm
import all FT.BaseScalar
import all FT.Basic
import all FT.Counts
import all FT.CountsDisj
import all FT.CountsFlags
import all FT.Delete
import all FT.DisjBasic
import all FT.EqualProjection
import all FT.Family
import all FT.Gaussian
import all FT.Induction
import all FT.Line
import all FT.Main
import all FT.MinPair
import all FT.Mixed
import all FT.Moment
import all FT.Numeric
import all FT.NumericBall
import all FT.NumericChord
import all FT.NumericDefs
import all FT.NumericMain
import all FT.Pair
import all FT.PairEstimate
import all FT.ProjectStep
import all FT.Projection
import all FT.Rigidity
import all FT.RigidityExchange
import all FT.RigidityGeometry
import all FT.RigidityMember
import all FT.RigidityWeights
import all FT.ScaledProjection
import all FT.Shadow
import all FT.ShadowOps
import all FT.ShadowTri
import all FT.Small
import all FT.Spectrum
import all FT.SpectrumDefs
import all FT.SpectrumFilter
import all FT.SpectrumLeading
import all FT.SpectrumScalar
import all FT.StarSmall
import all FT.Telescope
import all FT.Transversal
import all FT
import all Width.Binary
import all Width.Boundary
import all Width.Chords
import all Width.Compare
import all Width.Cost
import all Width.Dual
import all Width.Fibers
import all Width.Gaussian
import all Width.Log
import all Width.Main
import all Width.Pair
import all Width.Projection
import all Width.Reduction
import all Width.Regular
import all Width.Shadow
import all Width
import all Solution
import Lean.Util.CollectAxioms
import Lean.Data.Json

/-! Check the configured theorem inventory and all declarations in the proof libraries. -/
open Lean

set_option maxHeartbeats 12000000 in
run_cmd do
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let names ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let policy ← IO.ofExcept <| cfg.getObjValAs? (Array String) "permitted_axioms"
  unless (policy.map String.toName).qsort Name.lt == allowed.qsort Name.lt do
    throwError "Comparator policy differs from the standard three"
  let env ← getEnv
  let challenge ← IO.FS.readFile "Challenge.lean"
  unless names.size > 0 && names.toList.Nodup &&
      names.size == ((challenge.splitOn "\n").filter (·.startsWith "theorem ")).length do
    throwError "Check the number and uniqueness of the challenge targets"
  for name in names do
    let n := name.toName
    let some _ := env.find? n | throwError "Missing solution theorem {n}"
    let axs ← collectAxioms n
    logInfo m!"{n} uses {axs}"
    for a in axs do
      unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
  let roots := #[`FT, `Width, `Solution]
  let modules := env.header.moduleNames.map fun m => roots.any (·.isPrefixOf m)
  let mut count := 0
  for (n, _) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules[idx.toNat]! then
        for a in ← collectAxioms n do
          unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
        count := count + 1
  unless count ≥ names.size do throwError "Incomplete solution import"
  logInfo m!"Checked {names.size} targets and {count} declarations across the solution modules"
