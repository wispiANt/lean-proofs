module

public import Joined.TripleMeanScale

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_draw_ratios (D k t P m y ρ : ℝ) (ht : 0 < t) (hd : t ≤ D) (hp : 2 ≤ P)
    (hP : P ≤ D) (hk : 0 ≤ k) (hk' : k ≤ D) (hk₃ : k ≤ 3*t) (hm : 0 ≤ m)
    (hm' : m ≤ 2) (hy : 0 ≤ y) (hy' : y ≤ 1) (hr : 1/P ≤ ρ)
    (hx : |k-m*t| ≤ ρ*t) (hz : |k-y*D| ≤ 4*ρ*t) :
    let u := (k/t)*(1-k/D)*(D/(D-1))
    u ≤ 6 ∧ |u-m*(1-y)| ≤ 15*ρ ∧ |k/D-y| ≤ 4*ρ := by
  intro u
  have hD : 0 < D := by linarith
  have hP' : 0 < P := by linarith
  have hr' : 0 ≤ ρ := le_trans (by positivity) hr
  have hd' : 0 < D-1 := by linarith
  have ha : |k/t-m| ≤ ρ := by
    rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    simpa [mul_comm] using hx
  have hb : |k/D-y| ≤ 4*ρ := by
    rw [div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
    exact (by simpa [mul_comm] using hz : |k-D*y| ≤ 4*ρ*t).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have hc : D/(D-1)-1 ≤ 2*ρ := by
    have he : D/(D-1)-1 = 1/(D-1) := by field_simp; ring
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 2 by norm_num))
    rw [← mul_div_assoc,div_le_div_iff₀ hd' hP']
    linarith
  have hh : D/(D-1) ≤ 2 := by rw [div_le_iff₀ hd']; linarith
  have hh' : 1 ≤ D/(D-1) := by rw [le_div_iff₀ hd']; linarith
  have h₁ : k/t ≤ 3 := (div_le_iff₀ ht).mpr hk₃
  have h₂ : 0 ≤ 1-k/D := sub_nonneg.mpr ((div_le_one hD).mpr hk')
  have h₃ : 1-k/D ≤ 1 := sub_le_self _ (by positivity)
  have h₄ : k/t*(1-k/D) ≤ 3 := (mul_le_of_le_one_right (by positivity) h₃).trans h₁
  refine ⟨(mul_le_mul h₄ hh (by positivity) (by norm_num)).trans (by norm_num),?_,hb⟩
  rw [show u-m*(1-y) = k/t*(1-k/D)*(D/(D-1)-1) + (k/t-m)*(1-k/D) + m* -(k/D-y) by unfold u; ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ k/t by positivity),
    abs_of_nonneg (sub_nonneg.mpr hh'),abs_of_nonneg h₂,abs_of_nonneg hm,abs_neg]
  nlinarith [mul_le_mul h₄ hc (sub_nonneg.mpr hh') (by norm_num),
    mul_le_mul ha h₃ h₂ hr',mul_le_mul hm' hb (abs_nonneg _) (by norm_num)]

end Window.Pairs
