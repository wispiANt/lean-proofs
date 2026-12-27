module

public import MeshCertificate

@[expose] public section

/-! One Boolean for entropy-only blocks. Shared data are assembled by
construction so no compatibility equalities remain as assumptions. -/
namespace TwoColours.Cells
open Reduced

structure Certificate where
  raw : Mesh
  table : Program raw.count
  first : AffineCell
  zero : ZeroPlan

namespace Certificate
variable (b : Certificate)

def mesh : Mesh :=
  { b.raw with cells := fun i =>
    let c := b.raw.cells i
    let fn := fun j => if j ≤ 2 then c.band.shift j else Fr.nat 0
    { c with band := { c.band with shift := fn } } }

def program : Program b.mesh.count :=
  { b.table with bands := fun i =>
    if i.val = 0 then b.table.bands 0 else (b.mesh.cells (i.val-1)).band }

def check (q : ℕ → Quote) :=
  b.mesh.tests b.program q && b.mesh.initialCheck b.first &&
  b.mesh.rowsOK b.program (b.first.frame b.mesh.w b.mesh.l b.mesh.H b.mesh.prec) &&
  b.zero.check b.mesh b.program

theorem weighted {q : ℕ → Quote} (prices : b.mesh.evidence q) (ok : b.check q = true)
    {r : ℕ} (hl : b.raw.l ≤ r) (hu : r ≤ b.raw.H) : Weighted r := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨tests,pre⟩,rows⟩,zero⟩ := ok
  refine Mesh.of_rows (t := b.mesh) (a := b.program) (Mesh.checked (t := b.mesh) (a := b.program) hl hu tests) prices ?_ ?_ pre rows zero hl hu
  · intro i _ j hj
    simp [mesh,not_le.mpr hj]
  · intro i
    rfl

theorem weightedEntropy (N L : ℕ → Fr) (ok : b.check (fun i => .entropy (N i) (L i)) = true)
    {r : ℕ} (hl : b.raw.l ≤ r) (hu : r ≤ b.raw.H) : Weighted r :=
  b.weighted (q := fun i => .entropy (N i) (L i)) (fun _ _ => True.intro) ok hl hu

end Certificate
end TwoColours.Cells
