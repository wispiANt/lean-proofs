module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_strip (P δ q C J h₀ : ℝ) (hp : 0 < P) (hδ : 0 < δ)
    (hq : 1 ≤ q) (hh : |h₀| ≤ P/64) (hs : δ ≤ 1/20) (hc : 2*C*J ≤ δ*P/(20*q)) :
    let t := δ*P/(20*q)
    let u := δ*P/(8*q)
    let v := 2*δ*P+t
    0 < t ∧ t+2*C*J ≤ u ∧ v+2*C*J ≤ 4*P ∧ 0 ≤ u ∧
      u+t ≤ δ*P/(5*q) ∧ 2*δ*P ≤ v-t ∧ h₀-5*P ≤ t ∧ 4*P ≤ h₀+5*P ∧
      h₀-P/8 ≤ u+t ∧ v-t ≤ h₀+P/8 := by
  intro t u v
  have h₁ : 0 < t := by unfold t;positivity
  have h₂ : t ≤ δ*P := div_le_self (by positivity) (by linarith)
  have h₃ : u = 5/2*t := by unfold u t;field_simp;ring
  have h₄ : δ*P/(5*q) = 4*t := by unfold t;field_simp;ring
  have h₅ := mul_le_mul_of_nonneg_right hs hp.le
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  change 2*C*J ≤ t at hc
  unfold v
  exact ⟨h₁,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

end Window.Pairs
