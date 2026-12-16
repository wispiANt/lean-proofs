module

import Solution
import Lean.Util.CollectAxioms
import Lean.Data.Json

/-! Check the configured target list and all declarations in the proof libraries. -/
open Lean

set_option maxHeartbeats 60000000 in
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
  -- These six Boolean identities are audited independently of the mathematical targets.
  let tables := #[`UI4.weight₀, `UI4.weight₁, `UI4.weight₂,
    `UI4.sandwich₄, `UI4.sandwich₅, `UI4.sandwich₆]
  for n in names.map String.toName ++ tables do
    let some _ := env.find? n | throwError "Missing solution theorem {n}"
    let axs ← collectAxioms n
    logInfo m!"{n} uses {axs}"
    for a in axs do
      unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
  let roots := #[`Zhang, `Recht, `Zhao, `Norms, `Cubic, `UI3, `UI4, `Solution, `Combined]
  let modules := env.header.moduleNames.map fun m => roots.any (·.isPrefixOf m)
  let mut count := 0
  for (n, _) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules[idx.toNat]! then
        for a in ← collectAxioms n do
          unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
        count := count + 1
  unless count ≥ names.size do throwError "Incomplete solution import"
  logInfo m!"Checked {names.size} targets, {tables.size} table checks and {count} declarations across the solution modules"
