module

public import EH26.ParamCounts

/-! A single upper bound for the non-dense gains, uniform in the band
count. C covers both the dense supplement and the fixed slot protocol. -/

@[expose] public section
namespace EH26.Param
open EH25.Geo Cells.Grid

def allowance (B C d : Nat) :=
  (largest B d:Rat)^2 + ((256*B:Nat):Rat)*((d:Rat)/logL d) +
  (C:Rat)*((d:Rat)/loglog d) + (C:Rat)*logL d +
  (multiplier B:Rat)*((d:Rat)/logL d)

theorem allowance_small (B C : Nat) : Sublinear (allowance B C) :=
  ((((Sublinear.grid B).add (Sublinear.overLog.scale (256*B))).add
    (Sublinear.overLoglog.scale C)).add (Sublinear.logarithm.scale C)).add
    (Sublinear.overLog.scale (multiplier B))

theorem supplement_bound (C d : Nat) :
    (C:Rat)*d/(loglog d:Rat)^2 ≤ (C:Rat)*((d:Rat)/loglog d) := by
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
    (show 1 ≤ loglog d by unfold loglog; omega))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=d)))
  rw [Rat.natCast_ofNat,Rat.mul_one] at e
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) (vpos d))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (vpos d))),Rat.pow_succ,Rat.pow_one,
    ← Rat.mul_assoc,Rat.mul_assoc (C:Rat),Rat.div_mul_cancel (Rat.ne_of_gt (vpos d))]
  exact e

theorem gain_bound (B C : Nat) {d q : Nat} (p : 0 < d) (h : q ≤ d)
    (g : (largest B d:Rat)^2 ≤ d) : gain B C q d ≤ allowance B C d := by
  have a := Rat.mul_le_mul_of_nonneg_left (trunc_bound B p h g) (Rat.natCast_nonneg (a:=d))
  rw [Rat.div_def] at a
  rw [gain,heavy_count,allowance,Rat.div_def]
  have e := sparse_gain B h
  rw [Rat.div_def] at e
  have v := supplement_bound C d
  rw [Rat.div_def] at v
  grind

theorem grid_ready (B : Nat) : Eventually fun d => 0 < d ∧ (largest B d:Rat)^2 ≤ d := by
  apply ((grows 1).and (Sublinear.grid B 1)).map
  intro d e
  have b := e.2
  simp only [Rat.natCast_ofNat,Rat.one_mul] at b
  exact ⟨e.1.1,b⟩

end EH26.Param
