module

public import Lean

/-! Axiom probe run by scripts/axiom-probe.py through `lake env lean --run`.

Arguments: solution module, challenge module, a file of exact declaration names
(one per line) and an output path. Imports only the solution module, fails if it
transitively imports the challenge module, and writes a JSON object mapping each
name to null (not declared) or its kind and transitive axioms. Names are data:
nothing read from the files is elaborated as Lean code.
-/

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

public def main (args : List String) : IO UInt32 := do
  let [solution, challenge, namesFile, outFile] := args
    | throw <| IO.userError "usage: AxiomProbe <solution> <challenge> <names-file> <out-file>"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := solution.toName }] {}
  let challengeName := challenge.toName
  for m in env.header.moduleNames do
    if challengeName.isPrefixOf m then
      throw <| IO.userError s!"{solution} imports the challenge module {m}"
  let mut out : Array (String × Json) := #[]
  for line in ← IO.FS.lines namesFile do
    if line.isEmpty then continue
    let name := line.toName
    let entry ← match env.find? name with
      | none => pure Json.null
      | some info => do
        let (axioms, _) ← (collectAxioms name : CoreM (Array Name)).toIO
          { fileName := "<axiom-probe>", fileMap := default } { env }
        pure <| Json.mkObj [("kind", kindOf info), ("axioms", toJson (axioms.map toString))]
    out := out.push (name.toString, entry)
  IO.FS.writeFile outFile (Json.mkObj out.toList).compress
  return 0
