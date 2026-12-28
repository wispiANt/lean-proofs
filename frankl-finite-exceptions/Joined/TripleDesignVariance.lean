module

public import Joined.TripleGroupVariances

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_design_variance (n k : ℕ) (r t u P c d d₀ : ℝ) (v : ℝ≥0)
    (hr : 16 ≤ r) (ht : 0 < t) (hu : 0 < u) (hP : 0 < P)
    (hn : (n:ℝ) = r*t) (hk : (k:ℝ) = r*u) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd₀ : 0 < d₀)
    (hv : (v:ℝ) = (1-1/r)*(c+d)/(r*P^2)) (hsmall : d₀*(v:ℝ) ≤ 1/32) :
    let W := t/n*c/P^2 + u/k*d/P^2
    (v:ℝ) = (1-1/r)*W ∧ W ≤ 1+1/d₀ ∧
    ∀ i j : ℕ, (i:ℝ) ≤ 4*t → (j:ℝ) ≤ 4*u →
      (i:ℝ)/n*c + (j:ℝ)/k*d ≤ 4*(1+1/d₀)*P^2 := by
  intro W
  have hR : 0 < r := by linarith
  have hw : 0 ≤ W := by unfold W; positivity
  have he : (v:ℝ) = (1-1/r)*W := by
    unfold W
    rw [hn,hk,hv]
    field_simp
    <;> ring
  have hW : W ≤ 1+1/d₀ := by
    have h : 1/2 ≤ 1-1/r := by
      have : 1/r ≤ 1/2 := by rw [div_le_div_iff₀ hR (by norm_num)]; linarith
      linarith
    have hv' := mul_le_mul_of_nonneg_right h hw
    rw [← he] at hv'
    have h' : W ≤ 1/d₀ := (le_div_iff₀ hd₀).mpr (by nlinarith)
    linarith
  refine ⟨he,hW,?_⟩
  intro i j hi hj
  calc
    _ ≤ 4*t/n*c + 4*u/k*d := by gcongr
    _ = 4*W*P^2 := by unfold W; field_simp <;> ring
    _ ≤ _ := by gcongr

end Window.Pairs
