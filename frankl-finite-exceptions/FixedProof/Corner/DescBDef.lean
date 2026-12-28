module

public import FixedProof.Corner.Defs

@[expose] public section

/-! One definition shared by `IfDesc` and the modules `DescB*`: the weight of the paths that stay in the window but end with a
radius far below the ideal one. No `sorry`. -/
open Finset
namespace Corner
namespace Dat
variable {r : ℕ} (P : Dat r)

/-- the level of the drift bound: some radius is below `x_m - εt/(16r)` -/
def Lo (x : Nd r) : Prop := ∃ i, P.XX x i < P.x x.m - P.ep * P.t / (16 * r)

open Classical in
/-- weight of the paths whose first `k` steps are in the window and whose last node satisfies `Lo` -/
noncomputable def low (κ : ℝ) : ℕ → Nd r → ℝ
  | 0, x => if P.Ok x ∧ P.Lo x then 1 else 0
  | k + 1, x => if P.Ok x then ∑ i, P.pr x i * low κ k (P.child κ x i) else 0

end Dat
end Corner
