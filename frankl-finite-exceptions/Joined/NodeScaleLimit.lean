module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_scale_limit {ι : Type*} (f : Filter ι) (P L M u : ι → ℝ)
    (q C : ℝ) (hq : 0 < q) (hc : 0 ≤ C) (hp : Tendsto P f atTop)
    (h : ∀ᶠ i in f, 0 ≤ L i ∧ L i ≤ P i^(11/10:ℝ) ∧ M i = 10*q*L i ∧
      0 ≤ u i ∧ u i ≤ C*P i^(-(196/100):ℝ)) :
    Tendsto (fun i => L i/P i^4) f (𝓝 0) ∧ Tendsto (fun i => L i*u i) f (𝓝 0) ∧
      Tendsto (fun i => (2*M i)^(3/2:ℝ)/P i^2) f (𝓝 0) := by
  have small (a b : ℝ) (hb : 0 < b) :
      Tendsto (fun i => a*P i^(-b)) f (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hb).comp hp).const_mul a
  have hp' := hp.eventually (eventually_gt_atTop 0)
  have hs : ∀ᶠ i in f, 0 ≤ L i/P i^4 ∧ L i/P i^4 ≤ 1*P i^(-(29/10):ℝ) ∧
      0 ≤ L i*u i ∧ L i*u i ≤ C*P i^(-(86/100):ℝ) ∧
      0 ≤ (2*M i)^(3/2:ℝ)/P i^2 ∧
      (2*M i)^(3/2:ℝ)/P i^2 ≤ (20*q)^(3/2:ℝ)*P i^(-(7/20):ℝ) := by
    filter_upwards [hp',h] with i hi hh
    obtain ⟨hl,hl',hm,hu,hu'⟩ := hh
    rw [hm]
    refine ⟨by positivity,?_,by positivity,?_,by positivity,?_⟩
    · apply (div_le_div_of_nonneg_right hl' (by positivity : 0 ≤ P i^4)).trans
      rw [one_mul,← Real.rpow_natCast,← Real.rpow_sub hi]
      norm_num
    · apply (mul_le_mul hl' hu' hu (by positivity)).trans
      rw [mul_left_comm,← Real.rpow_add hi]
      norm_num
    · rw [show 2*(10*q*L i) = 20*q*L i by ring,Real.mul_rpow (by positivity) hl]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hl hl' (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)) (by positivity : 0 ≤ P i^2)).trans
      rw [← Real.rpow_mul hi.le,mul_div_assoc,← Real.rpow_natCast,← Real.rpow_sub hi]
      norm_num
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small 1 (29/10) (by norm_num))
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small C (86/100) (by norm_num))
      (hs.mono fun _ h => h.2.2.1) (hs.mono fun _ h => h.2.2.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small ((20*q)^(3/2:ℝ)) (7/20) (by norm_num))
      (hs.mono fun _ h => h.2.2.2.2.1) (hs.mono fun _ h => h.2.2.2.2.2)⟩

end Window.Pairs
