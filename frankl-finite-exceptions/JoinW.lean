module

public import JoinG3
public import Joined.Window.DiffuseConclusion
public import Joined.Recover.DeviationRecovery
public import Joined.Recover.BoundedWidthG1
public import Joined.G4Diffuse
public import Joined.Location.LocationTargets
public import Joined.GainNodes.PairTree
public import Joined.Short.X1Complete
public import Joined.Join.Leaves

@[expose] public section

/-! Theorem W without hypotheses. -/

namespace Window

open WindowJoin WindowShort

/-- **Theorem W**, from Theorem H, Theorem X1, Theorem X2 and the recovery estimates. -/
theorem finite_window : Stmt_W := by
  have H := GainNodes.theorem_H
  obtain ⟨δ₁, hδ₁, hX⟩ := theorem_X1 (1/3) (by norm_num)
  have h₀ : 0 < min δ₁ (1/20) := lt_min hδ₁.1 (by norm_num)
  exact theorem_W Recover.diffuse_bounded Recover.deviation_recovery stmt_G3 Diffuse.diffuse_diverging
    (Location.location_theorem H) (Location.precision_theorem H) (by norm_num) le_rfl h₀
    ((theoremX1_iff _ _).mp (hX _ h₀ (min_le_left _ _))) (theorem_X2 h₀ (min_le_right _ _))

end Window
