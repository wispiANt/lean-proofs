module

public import Joined.NodeEventualGrowth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_drift_growth {ι : Type*} (f : Filter ι) (P : ι → ℝ)
    (H c : ℝ) (hH : 0 ≤ H) (hc : 0 < c) (hp : Tendsto P f atTop) :
    ∀ᶠ i in f, ∀ W L S K : ℝ, 0 ≤ W → W ≤ P i^(11/10:ℝ) →
      0 ≤ L → L ≤ P i^(11/10:ℝ) → 0 ≤ S → S ≤ P i → c*P i^2 ≤ K →
      4*H*(W+L)*(S*(4+4*Real.log (P i))) ≤ P i*K := by
  filter_upwards [hp.eventually (eventually_ge_atTop 1),
    (node_eventual_growth f P hp (21/10) 3 (64*H/c) (by norm_num)).1,
    (node_eventual_growth f P hp (21/10) 3 (64*H/c) (by norm_num)).2] with i hi h₁ h₂
  intro W L S K hW hw hL hl hS hs hk
  have hp' : 0 < P i := by linarith
  have hg := Real.log_nonneg hi
  have h₃ : P i^(21/10:ℝ) = P i^(11/10:ℝ)*P i := by
    rw [show (21/10:ℝ) = 11/10+1 by norm_num,Real.rpow_add hp',Real.rpow_one]
  rw [h₃,Real.rpow_ofNat] at h₁ h₂
  have h₄ := mul_le_mul_of_nonneg_right h₁ hc.le
  have h₅ := mul_le_mul_of_nonneg_right h₂ hc.le
  field_simp at h₄ h₅
  calc
    _ ≤ 4*H*(P i^(11/10:ℝ)+P i^(11/10:ℝ))*(P i*(4+4*Real.log (P i))) := by gcongr
    _ ≤ P i*(c*P i^2) := by field_simp;linarith only [h₄,h₅]
    _ ≤ _ := by gcongr

end Window.Pairs
