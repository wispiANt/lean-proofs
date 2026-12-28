module

public import Joined.NodeEventualGrowth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_clip_growth {ι : Type*} (f : Filter ι) (P S : ι → ℝ)
    (q C : ℝ) (hq : 1 ≤ q) (hC : 0 < C) (hp : Tendsto P f atTop)
    (hs : ∀ᶠ i in f, P i^(99/100:ℝ) ≤ S i ∧ S i ≤ P i) :
    ∀ᶠ i in f, let L := (↑⌊P i^(11/10:ℝ)⌋₊:ℝ)
      let M := 10*q*L
      1 ≤ L ∧ 1 ≤ M ∧ L ≤ P i^(11/10:ℝ) ∧ M ≤ P i^(6/5:ℝ) ∧
      L*(2*C) ≤ 16*S i^2 ∧ 128*(Real.log (4*M*P i^4)+2)*S i^2 ≤ L^2 := by
  filter_upwards [hp.eventually (eventually_ge_atTop 4),hs,
    (node_eventual_growth f P hp (11/10) (6/5) (10*q) (by norm_num)).1,
    (node_eventual_growth f P hp (11/10) (198/100) (2*C) (by norm_num)).1,
    (node_eventual_growth f P hp 2 (22/10) (1024*8) (by norm_num)).2,
    (node_eventual_growth f P hp 2 (22/10) (1024*2) (by norm_num)).1] with i hi hs' hM hc hg hg'
  intro L M
  have hp' : 0 < P i := by linarith
  have hp₁ : 1 ≤ P i := by linarith
  have hl : L ≤ P i^(11/10:ℝ) := Nat.floor_le (by positivity)
  have hl' : P i^(11/10:ℝ) < L+1 := Nat.lt_floor_add_one _
  have h₁ : P i ≤ P i^(11/10:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp₁ (show (1:ℝ) ≤ 11/10 by norm_num)
  have h₂ : 1 ≤ L := by linarith
  have hm : 1 ≤ M := by unfold M;nlinarith
  have hm' : M ≤ P i^(6/5:ℝ) := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 10*q)).trans hM
  have hu : 0 ≤ S i := (by positivity : 0 ≤ P i^(99/100:ℝ)).trans hs'.1
  refine ⟨h₂,hm,hl,hm',?_,?_⟩
  · have h₃ := pow_le_pow_left₀ (by positivity) hs'.1 2
    rw [← Real.rpow_mul_natCast (by positivity)] at h₃
    norm_num at h₃ hc
    nlinarith
  · have h₃ : 4*M*P i^4 ≤ P i^8 := by
      have h₄ : M ≤ P i^2 := hm'.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hp₁ (show (6/5:ℝ) ≤ 2 by norm_num))
      calc
        _ ≤ P i^2*P i^2*P i^4 := by gcongr;nlinarith
        _ = _ := by ring
    have hh := Real.log_le_log (by positivity) h₃
    rw [Real.log_pow] at hh
    push_cast at hh
    have h₄ : P i^(22/10:ℝ) ≤ 4*L^2 := by
      rw [show (22/10:ℝ) = (11/10:ℝ)*(↑(2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hp'.le]
      nlinarith
    rw [Real.rpow_two] at hg hg'
    have h₅ : 0 ≤ Real.log (P i) := Real.log_nonneg hp₁
    have h₆ := mul_le_mul_of_nonneg_right hh (sq_nonneg (S i))
    have h₇ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hs'.2 2) h₅
    linarith only [h₆,h₇,hg,hg',h₄,pow_le_pow_left₀ hu hs'.2 2]

end Window.Pairs
