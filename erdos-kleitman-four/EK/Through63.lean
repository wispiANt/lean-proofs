module

public import EK.FinishFinite
public import EK.TripleTree
public import EK.LocalFinite
public import EK.LocalScalarLarge
public import EK.Residual

@[expose] public section


open Finset EMC
namespace EK

theorem residual_nonneg {k : ℕ} (hk : 4 ≤ k) (F : Family k) :
    ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X := by
  apply Residual.Y_nonneg hk F
  intro α _ _ hn G hg
  rcases le_or_gt k 63 with hz|hz
  · exact LocalSpec.finite_supersaturation hk hz hn hg
  · exact LocalSpec.large_case (by omega) hn hg

theorem sharp_through_63 {k : ℕ} (hk : 1 ≤ k) (hz : k ≤ 63) : Sharp k := by
  by_cases h : 4 ≤ k
  · exact sharp_finite_of_nonneg h hz (fun F _ _ _ _ _ => residual_nonneg h F)
  have : k ≤ 3 := by omega
  interval_cases k
  · exact sharp_one
  · exact sharp_two
  · exact sharp_three

end EK
