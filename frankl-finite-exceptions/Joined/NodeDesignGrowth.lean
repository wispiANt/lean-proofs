module

public import Joined.NodeEventualGrowth
public import Joined.NodeTiltScale

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_design_growth {ι : Type*} (f : Filter ι) (P : ι → ℝ) (hp : Tendsto P f atTop)
    (q Y R H δ A W : ℝ) (hq : 1 ≤ q) (hy : 2 ≤ Y) (hr : 0 ≤ R)
    (hd : 0 < δ) (ha : 0 ≤ A) (hw : 0 ≤ W) :
    ∀ᶠ i in f, ∀ D B S L : ℝ, 1 ≤ D → D ≤ P i^(1/100:ℝ) →
      B ≤ P i^(1/100:ℝ) → P i^(99/100:ℝ) ≤ S → S ≤ P i →
      0 ≤ L → L ≤ P i^(11/10:ℝ) →
      let α := 2*Y*D/P i^2
      let X := R*(((2*Y)^2+1)*P i^(-(196/100):ℝ))
      72*Y*D ≤ P i^2 ∧ 4*D ≤ P i ∧ A*B ≤ P i^(1/8:ℝ) ∧
      W*12*(1+α*S^2) ≤ δ*P i/20 ∧
      R*((α*S)^2+(1/S)^2) ≤ X ∧ 0 ≤ X ∧ X+X ≤ 1/2 ∧ H*(X+X) ≤ 1/2 ∧
      (10*q*L+L)*(2*(X+X)) ≤ 1 := by
  let T := R*((2*Y)^2+1)
  have ht : 0 ≤ T := by unfold T; positivity
  have sm (a b : ℝ) (hb : 0 < b) : ∀ᶠ i in f, a*P i^(-b) ≤ 1 := by
    have h : Tendsto (fun i => a*P i^(-b)) f (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hb).comp hp).const_mul a
    exact h.eventually (ge_mem_nhds zero_lt_one)
  have gr (a b : ℝ) (hb : 1/100 < b) := (node_eventual_growth f P hp (1/100) b a hb).1
  filter_upwards [hp.eventually (eventually_ge_atTop 1),gr (72*Y) 2 (by norm_num),
    gr 4 1 (by norm_num),gr A (1/8) (by norm_num),gr (20*W*12*(1+2*Y)/δ) 1 (by norm_num),
    sm (4*T) (196/100) (by norm_num),sm (4*H*T) (196/100) (by norm_num),
    sm ((10*q+1)*4*T) (86/100) (by norm_num)] with i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro D B S L hD hD' hB hs hs' hl hl' α X
  have hp' : 0 < P i := zero_lt_one.trans_le hi
  obtain ⟨hu,hv⟩ := node_tilt_scale (P i) D Y S hi hD hy hD' hs hs'
  have he : X = T*P i^(-(196/100):ℝ) := by unfold X T;ring
  simp only [Real.rpow_one,Real.rpow_two] at h₁ h₂ h₄
  refine ⟨le_trans (by gcongr) h₁,le_trans (by gcongr) h₂,le_trans (by gcongr) h₃,
    ?_,mul_le_mul_of_nonneg_left hu hr,by unfold X; positivity,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h₄
    unfold α
    linarith only [h₄,mul_le_mul_of_nonneg_left hv hw]
  · rw [he]; linarith only [h₅]
  · rw [he]; linarith only [h₆]
  · rw [he]
    calc
      _ ≤ (10*q*P i^(11/10:ℝ)+P i^(11/10:ℝ))*(2*(T*P i^(-(196/100):ℝ)+T*P i^(-(196/100):ℝ))) := by gcongr
      _ = (10*q+1)*4*T*P i^(-(86/100):ℝ) := by
        rw [show -(86/100:ℝ) = 11/10+ -(196/100) by norm_num,Real.rpow_add hp']
        ring
      _ ≤ _ := h₇

end Window.Pairs
