module

public meta import Lean.Elab.Term

public meta section
open Lean
elab "packed" s:str : term => do
  let mut n := 0
  let mut part := 0
  let mut bits := 0
  for c in s.getString.toList do
    part := part * 16 + (if c ≥ 'a' then c.toNat - 87 else c.toNat - 48)
    bits := bits + 4
    if bits == 60 then
      n := (n <<< bits) + part
      part := 0
      bits := 0
  return mkRawNatLit ((n <<< bits) + part)

end
