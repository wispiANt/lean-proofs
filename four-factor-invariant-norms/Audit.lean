module

import Solution
import Lean.Util.CollectAxioms
import Lean.Data.Json

/-! Check the actual Comparator inventory and all declarations in the proof libraries. -/
open Lean

set_option maxHeartbeats 200000000 in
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
  -- Check the supporting theorems and the finite certificate results too.
  let tables := #[`UI4.weight₀, `UI4.weight₁, `UI4.weight₂,
    `UI4.sandwich₄, `UI4.sandwich₅, `UI4.sandwich₆, `UI4.fourier, `UI4.lower_sharp, `UI4.upper_sharp,
    `UI4.Small.Cert.Fast.cancel4, `UI4.Small.Cert.Fast.cancel5,
    `UI4.Small.Cert.Fast.cancel6, `UI4.Small.Cert.Fast.cancel7]
  for n in names.map String.toName ++ tables do
    let some _ := env.find? n | throwError "Missing solution theorem {n}"
    let axs ← collectAxioms n
    logInfo m!"{n} uses {axs}"
    for a in axs do
      unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
  let roots := #[`Zhang, `Recht, `Four, `Norms, `Cubic, `UI3, `UI4, `Solution]
  let modules := env.header.moduleNames.map fun m => roots.any (·.isPrefixOf m)
  let mut count := 0
  for (n, _) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules[idx.toNat]! then
        for a in ← collectAxioms n do
          unless allowed.contains a do throwError "Unexpected dependency {a} in {n}"
        count := count + 1
  unless count ≥ names.size do throwError "Incomplete solution import"
  logInfo m!"Checked {names.size} targets, {tables.size} supporting results and {count} declarations across the solution modules"
