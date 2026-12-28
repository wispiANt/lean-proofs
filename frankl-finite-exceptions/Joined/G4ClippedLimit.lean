module

public import Joined.G4ClipControl
public import Joined.G4GaussianTransfer
public import Joined.G4PrefixScores

@[expose] public section

/-! Clipped coupled scores for the no-ends transfer. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Diffuse

def g4ClipLength (a : Window.Parameters) : ℕ := a.r*g4Resolution a

def g4ClipScore (a : Window.Parameters) (v : Vec a.n) : Vec a.n :=
  if h : 0 < g4ClipLength a ∧ 2*g4ClipLength a ≤ a.n then
    centerVector (clipCoefficients v ⟨g4ClipLength a-1,by omega⟩ ⟨a.n-g4ClipLength a,by omega⟩)
  else 0

theorem G4_clip_geometry (s : Window.Sequence) (hs : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    ∀ᶠ i in atTop, let a := s.params i
      0 < g4ClipLength a ∧ 2*g4ClipLength a ≤ a.n := by
  filter_upwards [(G4_resolution_tendsto s hLam).eventually_gt_atTop 0,
    (G4_relative_ends_tendsto s hs).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hS hRatio
  let a := s.params i
  have hValid : a.Valid := (hs.1 i).1
  have hRn : 0 < a.r := lt_of_lt_of_le (by decide) hValid.1
  have hNn : 0 < a.n := by have := hValid.2.1; have := hValid.2.2; omega
  have hN : (0:ℝ) < a.n := by exact_mod_cast hNn
  refine ⟨Nat.mul_pos hRn hS,?_⟩
  change (g4ClipLength a:ℝ)/(a.n:ℝ) < 1/2 at hRatio
  have hb := (div_lt_iff₀ hN).mp hRatio
  exact_mod_cast (show (2:ℝ)*(g4ClipLength a:ℝ) ≤ a.n by linarith)

theorem G4_clip_score_properties (s : Window.Sequence) (hs : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (v : (i : ℕ) → Vec (s.params i).n)
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1 ∧ Antitone (v i).ofLp ∧ (∑ j, v i j) = 0)
    (hProjection : Tendsto (fun i => let a := s.params i
      ‖(endPrefixSpan a.n (g4ClipLength a)).starProjection (v i)‖) atTop (𝓝 0)) :
    let w (i : ℕ) := g4ClipScore (s.params i) (v i)
    Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0) ∧ Tendsto (fun i => ‖w i‖) atTop (𝓝 1) ∧
    (∀ᶠ i in atTop, let a := s.params i
      Antitone (w i).ofLp ∧ (∑ j, w i j) = 0 ∧ ∀ j, |w i j| ≤ 2/Real.sqrt (g4ClipLength a:ℝ)) := by
  intro w
  have hm : ∀ᶠ i in atTop, let a := s.params i
      ‖w i-v i‖^2 ≤ 4*‖(endPrefixSpan a.n (g4ClipLength a)).starProjection (v i)‖^2 +
        8*((g4ClipLength a:ℝ)/a.n) ∧
      Antitone (w i).ofLp ∧ (∑ j, w i j) = 0 ∧ ∀ j, |w i j| ≤ 2/Real.sqrt (g4ClipLength a:ℝ) := by
    filter_upwards [hv,G4_clip_geometry s hs hLam] with i hvi hgi
    simpa only [w,g4ClipScore,dite_eq_left hgi] using
      g4_clip_center_approximation hgi.1 hgi.2 (v i) hvi.2.1 hvi.2.2 hvi.1
  have hbound := (((hProjection.pow 2).const_mul 4).add
    ((G4_relative_ends_tendsto s hs).const_mul 8)).sqrt
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,Real.sqrt_zero] at hbound
  have hw₀ : Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hbound (Eventually.of_forall fun _ => norm_nonneg _)
      (hm.mono fun _ hi => Real.le_sqrt_of_sq_le hi.1)
  have hw₁ : Tendsto (fun i => ‖w i‖) atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hw₀
    have hu := (tendsto_const_nhds (x := (1:ℝ))).add hw₀
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine hl.squeeze' hu ?_ ?_
    · filter_upwards [hv] with i hi
      have h := norm_sub_norm_le (v i) (w i)
      rw [hi.1,norm_sub_rev] at h
      linarith only [h]
    · filter_upwards [hv] with i hi
      have he : w i-v i+v i = w i := sub_add_cancel _ _
      have h := norm_add_le (w i-v i) (v i)
      rw [he,hi.1] at h
      linarith only [h]
  exact ⟨hw₀,hw₁,hm.mono fun _ hi => hi.2⟩

def g4PullbackError (C : ℝ) (a : Window.Parameters) : ℝ :=
  2*C*(2*Real.log (2+(g4Resolution a:ℝ))+4)/
    (g4Sigma a*Real.sqrt (g4ClipLength a:ℝ))

theorem G4_pullback_error_tendsto (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => g4PullbackError C (s.params i)) atTop (𝓝 0) := by
  let S (i : ℕ) : ℝ := g4Resolution (s.params i)
  have hS : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.comp (G4_resolution_tendsto s hLam)
  have hS' : Tendsto (fun i => 2+S i) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) hS
  have hlog : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hinv : Tendsto (fun i => 1/Real.sqrt (2+S i)) atTop (𝓝 0) :=
    by
      simp_rw [one_div]
      exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        (Real.tendsto_sqrt_atTop.comp hS')
  have hlim := (((hlog.comp hS').const_mul 2).add (hinv.const_mul 4)).const_mul (4*C)
  simp only [mul_zero,add_zero] at hlim
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [G4_sigma_bounds s hs] with i hi
    unfold g4PullbackError
    have hp : 0 ≤ Real.log (2+(g4Resolution (s.params i):ℝ)) := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity)))
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg (mul_nonneg (by norm_num) hp) (by norm_num)))
      (mul_nonneg hi.1.le (Real.sqrt_nonneg _))
  · filter_upwards [G4_sigma_bounds s hs,hS.eventually_ge_atTop 2,G4_sampling_rates s hs] with i hi hSi hr
    let a := s.params i
    have hr' : (0:ℝ) < a.r := by
      exact_mod_cast (show 0 < a.r from lt_of_lt_of_le (by decide) hr.1)
    have hSig := hi.1
    have hL : (0:ℝ) < g4ClipLength a := by
      rw [g4ClipLength,Nat.cast_mul]
      exact mul_pos hr' (by change 0 < S i; linarith)
    have hDen : Real.sqrt (2+S i) ≤ 2*(g4Sigma a*Real.sqrt (g4ClipLength a:ℝ)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by linarith),mul_pow,mul_pow,Real.sq_sqrt hL.le,g4ClipLength,Nat.cast_mul]
      have h₁ := mul_le_mul_of_nonneg_right hi.2.1 (show 0 ≤ (a.r:ℝ)*(S i) by positivity)
      have h₂ : 1/(2*(a.r:ℝ))*((a.r:ℝ)*S i) = S i/2 := by field_simp
      rw [h₂] at h₁
      nlinarith only [h₁,hSi]
    have hsqrt : 0 < Real.sqrt (2+S i) := Real.sqrt_pos.mpr (by linarith)
    have hnum : 0 ≤ 2*C*(2*Real.log (2+S i)+4) := by
      have := Real.log_nonneg (show 1 ≤ 2+S i by linarith)
      positivity
    change g4PullbackError C a ≤ 4*C*(2*(Real.log (2+S i)/Real.sqrt (2+S i))+
      4*(1/Real.sqrt (2+S i)))
    unfold g4PullbackError
    change 2*C*(2*Real.log (2+S i)+4)/(g4Sigma a*Real.sqrt (g4ClipLength a:ℝ)) ≤ _
    calc
      _ ≤ (2*C*(2*Real.log (2+S i)+4))/(Real.sqrt (2+S i)/2) :=
        div_le_div_of_nonneg_left hnum (half_pos hsqrt) ((div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hDen))
      _ = _ := by ring

end Diffuse
