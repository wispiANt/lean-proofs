module

public import Joined.G4ClippedLimit

@[expose] public section

/-! Unit slice-variance normalization preserves the sign of the score. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Diffuse

def g4NormalizedScore (a : Window.Parameters) (w : Vec a.n) (i : Fin a.n) : ℝ :=
  -w i/(Real.sqrt a.p*‖w‖)

theorem g4_normalize_score_sign (a : Window.Parameters) (w : Vec a.n)
    (hp : 0 < a.p) (hw : 0 < ‖w‖) (X : Window.Row a.n) :
    0 ≤ Window.score (g4NormalizedScore a w) X ↔ 0 ≤ -Window.score w.ofLp X := by
  unfold Window.score g4NormalizedScore
  rw [← sum_div,← sum_neg_distrib]
  rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hp) hw),zero_mul]

theorem g4_normalize_score_properties (a : Window.Parameters) (w : Vec a.n)
    (hp : 0 < a.p) (hw : 0 < ‖w‖) (hm : Antitone w.ofLp) (hs : ∑ j, w j = 0) :
    Monotone (g4NormalizedScore a w) ∧ (∑ j, g4NormalizedScore a w j) = 0 ∧
      a.p*(∑ j, (g4NormalizedScore a w j)^2) = 1 := by
  have hDen := mul_pos (Real.sqrt_pos.mpr hp) hw
  refine ⟨fun _ _ h => div_le_div_of_nonneg_right (neg_le_neg (hm h)) hDen.le,?_ ,?_⟩
  · unfold g4NormalizedScore
    rw [← sum_div,sum_neg_distrib,hs,neg_zero,zero_div]
  · unfold g4NormalizedScore
    simp_rw [div_pow,neg_sq]
    rw [← sum_div,← EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt hp.le,
      ← mul_div_assoc,div_self (mul_ne_zero hp.ne' (pow_ne_zero _ hw.ne'))]

theorem g4_normalize_max_limit (s : Window.Sequence) (hs : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (w : (i : ℕ) → Vec (s.params i).n)
    (hw : Tendsto (fun i => ‖w i‖) atTop (𝓝 1))
    (hBound : ∀ᶠ i in atTop, let a := s.params i
      ∀ j, |w i j| ≤ 2/Real.sqrt (g4ClipLength a:ℝ)) :
    Tendsto (fun i => Window.maxAbs (g4NormalizedScore (s.params i) (w i))) atTop (𝓝 0) := by
  let S (i : ℕ) : ℝ := g4Resolution (s.params i)
  have hS : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.comp (G4_resolution_tendsto s hLam)
  have hlim : Tendsto (fun i => 4/Real.sqrt (S i)) atTop (𝓝 0) := by
    have h : Tendsto (fun i => (Real.sqrt (S i))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        (Real.tendsto_sqrt_atTop.comp hS)
    simpa only [div_eq_mul_inv,mul_zero] using h.const_mul (4:ℝ)
  refine tendsto_const_nhds.squeeze' hlim
    (Eventually.of_forall fun _ => NNReal.coe_nonneg _) ?_
  filter_upwards [G4_sampling_rates s hs,hBound,hw.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hS.eventually_gt_atTop 0] with i hr hb hwi hSi
  let a := s.params i
  have hr' : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r from lt_of_lt_of_le (by decide) hr.1)
  have hp : 0 < a.p := (one_div_pos.mpr hr').trans_le hr.2.2.2.1
  have hL : 0 < (g4ClipLength a:ℝ) := by
    rw [g4ClipLength,Nat.cast_mul]
    exact mul_pos hr' hSi
  have hProd : Real.sqrt (S i) ≤ Real.sqrt a.p*Real.sqrt (g4ClipLength a:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hSi.le,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hL.le,g4ClipLength,Nat.cast_mul]
    have hp' := (div_le_iff₀ hr').mp hr.2.2.2.1
    have h : (1:ℝ) ≤ a.p*(a.r:ℝ) := hp'
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right h hSi.le
  apply g4_maxAbs_le_of_bound _ _ (by positivity)
  intro j
  have hw' : 0 < ‖w i‖ := (by norm_num : (0:ℝ) < 1/2).trans hwi
  unfold g4NormalizedScore
  rw [abs_div,abs_neg,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hw'.le)]
  refine (div_le_div_of_nonneg_right (hb j) (mul_nonneg (Real.sqrt_nonneg _) hw'.le)).trans ?_
  rw [div_div]
  have hDen : Real.sqrt (S i)/2 ≤ Real.sqrt (g4ClipLength a:ℝ)*(Real.sqrt a.p*‖w i‖) := by
    calc
      _ ≤ (Real.sqrt a.p*Real.sqrt (g4ClipLength a:ℝ))/2 :=
        div_le_div_of_nonneg_right hProd (by norm_num)
      _ ≤ (Real.sqrt a.p*Real.sqrt (g4ClipLength a:ℝ))*‖w i‖ :=
        (div_eq_mul_inv _ _).trans_le
          (mul_le_mul_of_nonneg_left (by norm_num; exact hwi.le) (by positivity))
      _ = _ := by ring
  exact (div_le_div_of_nonneg_left (by norm_num) (half_pos (Real.sqrt_pos.mpr hSi)) hDen).trans_eq (by ring)

end Diffuse
