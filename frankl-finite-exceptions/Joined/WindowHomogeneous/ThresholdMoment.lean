module

public import Joined.WindowHomogeneous.RowCutoff
public import Joined.WindowHomogeneous.SecondMoment

@[expose] public section

/-! `R²+E V²+∫gain(H) ≤ Cτ`: the threshold cutoff is within `O(√τ)` of `V₀` in `L²`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

/-- The conditions on the window that hold for `R = winR R₀ τ` and small `τ`. -/
structure RowSetup (d m N : ℕ) [NeZero d] (v : Fin N → ℝ) (τ R : ℝ) : Prop where
  scores : RowScores d m N v τ
  window : RowWindow d N τ R
  small : 120*τ ≤ 1
  large : 72 ≤ R
  ends : Real.exp (-R^2/144) ≤ τ

theorem RowSetup.neg (h : RowSetup d m N v τ R) : RowSetup d m N (-v) τ R :=
  ⟨h.scores.neg,h.window,h.small,h.large,h.ends⟩

theorem RowSetup.ok (h : RowSetup d m N v τ R) (hs : |s| ≤ R) : 80*(|s| *τ) ≤ 1 := by
  have := (h.window.use h.scores.pos.le hs).1
  have := mul_nonneg (abs_nonneg s) h.scores.pos.le
  linarith

theorem setup_winR {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ < τ₀ →
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      RowSetup d m N v τ (winR R₀ τ) := by
  obtain ⟨t,ht,ht₁,hk⟩ := winR_window hR₀
  refine ⟨min t (1/120),by positivity,fun τ hτ hτ₁ d m N _ v h => ?_⟩
  have h₁ : τ < 1/120 := hτ₁.trans_le (min_le_right _ _)
  obtain ⟨k₁,k₂,k₃⟩ := hk τ hτ (hτ₁.trans_le (min_le_left _ _))
  refine ⟨h,(k₃ h).1,by linarith,k₁,?_⟩
  have h₂ : Real.exp (-(winR R₀ τ)^2/144) ≤ endErr (winR R₀ τ) :=
    Real.exp_le_exp.mpr (by linarith)
  nlinarith

/-- One-sided decay: `E_sG² ≤ 6e^{36-s}` for a test that vanishes for `V < 0`. -/
theorem side_decay (h : RowSetup d m N v τ R) (hs₀ : 0 ≤ s) (hs : s ≤ R)
    {G : Finset (Fin N) → ℝ} (hG : ∀ U, |G U| ≤ 1)
    (hG₀ : ∀ U, ∑ i ∈ U, v i < -1 → G U = 0) :
    Real.sqrt (rowMean d m v (rowRate d) s fun U => (G U)^2) ≤
      Real.exp 20*Real.exp (-(s/2)) := by
  obtain ⟨k₁,k₂,-,-⟩ := h.window.use h.scores.pos.le (by rwa [abs_of_nonneg hs₀])
  have h₁ := rowMean_le_exp h.scores k₁ k₂ (θ := 1) (A := 3) (f := fun U => (G U)^2)
    (by rw [abs_one]; linarith [h.small,h.scores.pos]) (by
      rw [one_mul,abs_of_nonneg hs₀]; have := h.window.size; have := h.window.one; nlinarith)
    (by norm_num) fun U => by
      rw [one_mul]
      by_cases hV : ∑ i ∈ U, v i < -1
      · rw [hG₀ U hV]; norm_num; positivity
      · have h₂ : (G U)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hG U)
        have h₃ : Real.exp (-1) ≤ Real.exp (∑ i ∈ U, v i) := Real.exp_le_exp.mpr (not_lt.mp hV)
        have h₄ : 1 ≤ 3*Real.exp (-1) := by
          have := Real.exp_one_lt_d9
          rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos 1)]; linarith
        linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h₁.trans ?_⟩
  have h₅ : (Real.exp 20*Real.exp (-(s/2)))^2 = Real.exp 4*Real.exp (36*1^2-1*s) := by
    rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    congr 1; push_cast; ring
  rw [h₅]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h₆ : (2:ℝ)^2 ≤ Real.exp 1^4 := by
    have := Real.exp_one_gt_d9
    calc (2:ℝ)^2 ≤ 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h₇ : Real.exp 1^4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h₈ : (2.7:ℝ)^4 ≤ Real.exp 1^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
  rw [h₇] at h₈; norm_num at h₈ ⊢; linarith

theorem decay_integral {R : ℝ} (hR : 0 ≤ R) (A : ℝ) (hA : 0 ≤ A) :
    ∫ s in (0:ℝ)..R, A*(s*Real.exp (-(s/2))) ≤ 4*A := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => A*((-2*s-4)*Real.exp (-(s/2))))
      (A*(s*Real.exp (-(s/2)))) s := by
    have e₀ : HasDerivAt (fun s : ℝ => -(s/2)) (-(1/2)) s := ((hasDerivAt_id s).div_const 2).neg
    have e₁ : HasDerivAt (fun s : ℝ => -2*s-4) (-2*1) s :=
      ((hasDerivAt_id s).const_mul (-2)).sub_const 4
    refine ((e₁.mul e₀.exp).const_mul A).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : 0 ≤ A*((2*R+4)*Real.exp (-(R/2))) := by positivity
  simp only [mul_zero,zero_div,neg_zero,Real.exp_zero]
  linarith

/-- One side of `T_H`: `∫₀ᴿgain ≤ -E V₊²+O(τ)` for a test equal to `1{V > 0}` off `V = 0`. -/
theorem side_gain (h : RowSetup d m N v τ R) {G : Finset (Fin N) → ℝ}
    (hG : ∀ U, |G U| ≤ 1) (hG₀ : ∀ U, ∑ i ∈ U, v i < 0 → G U = 0)
    (hG₁ : ∀ U, 0 < ∑ i ∈ U, v i → G U = 1) :
    |(∫ s in (0:ℝ)..R, gain d m v s G)+setMean d m (fun U => (max (∑ i ∈ U, v i) 0)^2)| ≤
      400000*Real.exp 36*τ := by
  have hτ := h.scores.pos
  have hR : 0 ≤ R := by linarith [h.large]
  have := h.scores.nonempty
  have hGV (U : Finset (Fin N)) : G U*∑ i ∈ U, v i = max (∑ i ∈ U, v i) 0 := by
    rcases lt_trichotomy (∑ i ∈ U, v i) 0 with h₁ | h₁ | h₁
    · rw [hG₀ U h₁,max_eq_right h₁.le,zero_mul]
    · rw [h₁]; simp
    · rw [hG₁ U h₁,max_eq_left h₁.le,one_mul]
  have cg := gain_continuous (d := d) (m := m) v G
  have cr := rowMean_continuous (d := d) (m := m) v (fun U => max (∑ i ∈ U, v i) 0)
  have cr₂ : Continuous fun s =>
      2*rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0) := continuous_const.mul cr
  have h₁ : |∫ s in (0:ℝ)..R, (gain d m v s G+
      2*rowMean d m v (rowRate d) s (fun U => max (∑ i ∈ U, v i) 0))| ≤
      4*(38*τ*Real.exp 20) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hR).trans
      (le_trans ?_ (decay_integral hR (38*τ*Real.exp 20) (by positivity)))
    refine intervalIntegral.integral_mono_on hR
      ((cg.add cr₂).abs.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have h₂ := gain_translate h.scores (h.ok (by rw [abs_of_nonneg hs.1]; exact hs.2)) G
    simp only [hGV] at h₂
    refine h₂.trans ?_
    rw [abs_of_nonneg hs.1]
    refine (mul_le_mul_of_nonneg_left (side_decay h hs.1 hs.2 hG fun U hU =>
      hG₀ U (by linarith)) (mul_nonneg (mul_nonneg (by norm_num) hs.1) hτ.le)).trans
        (le_of_eq (by ring))
  rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _)
    (cr₂.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at h₁
  have h₃ := pos_integral h.scores h.window h.small h.large
  rw [setMean_zero] at h₃
  have h₄ : setMean d m (fun U => halfSq (∑ i ∈ U, v i)) =
      1/2*setMean d m (fun U => (max (∑ i ∈ U, v i) 0)^2) := by
    rw [← setMean_mul]; congr 1; funext U; unfold halfSq; ring
  rw [h₄] at h₃
  have h₅ := h.ends
  have h₆ : Real.exp 20 ≤ Real.exp 36 := Real.exp_le_exp.mpr (by norm_num)
  have h₇ : 1 ≤ Real.exp 36 := Real.one_le_exp (by norm_num)
  have h₈ := mul_le_mul_of_nonneg_left h₆ hτ.le
  have h₉ := mul_le_mul_of_nonneg_left h₇ hτ.le
  have b₁ := abs_le.mp h₁; have b₂ := abs_le.mp h₃
  rw [abs_le]; constructor <;> nlinarith

/-- `1{V ≥ 0}`. -/
noncomputable def thresholdTest (v : Fin N → ℝ) (U : Finset (Fin N)) : ℝ :=
  if 0 ≤ ∑ i ∈ U, v i then 1 else 0

/-- `E(T_H-V₀)²`, written on the path, is `O(τ)`. -/
theorem threshold_square (h : RowSetup d m N v τ R) :
    R^2+setMean d m (fun U => (∑ i ∈ U, v i)^2)+
      ∫ s in (-R)..R, gain d m v s (thresholdTest v) ≤ 800000*Real.exp 36*τ := by
  set H := thresholdTest v with hH
  let G : Finset (Fin N) → ℝ := fun U => 1-H U
  have cg := gain_continuous (d := d) (m := m) v
  have hHm (U : Finset (Fin N)) : |H U| ≤ 1 ∧ |G U| ≤ 1 := by
    unfold G H thresholdTest; split_ifs <;> simp
  have h₁ := side_gain h (fun U => (hHm U).1) (fun U hU => ite_eq_right (not_le.mpr hU))
    (fun U hU => ite_eq_left hU.le)
  have hn (U : Finset (Fin N)) : ∑ i ∈ U, (-v) i = -∑ i ∈ U, v i := by
    simp [sum_neg_distrib]
  have h₂ := side_gain h.neg (G := G) (fun U => (hHm U).2) (fun U hU => by
      rw [hn] at hU
      have : H U = 1 := ite_eq_left (by linarith)
      unfold G; rw [this,sub_self]) (fun U hU => by
      rw [hn] at hU
      have : H U = 0 := ite_eq_right (by linarith)
      unfold G; rw [this,sub_zero])
  simp only [hn] at h₂
  have h₃ : ∫ s in (-R)..0, gain d m v s H = -R^2+∫ s in (0:ℝ)..R, gain d m (-v) s G := by
    have e₁ (s : ℝ) : gain d m v s H = 2*s-gain d m v s G := by
      have := gain_sub (d := d) (m := m) (v := v) (s := s) (fun _ => 1) G
      rw [gain_one h.scores] at this
      rw [← this]; congr 1; funext U; unfold G; ring
    simp only [e₁]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((cg G).intervalIntegrable _ _)]
    have e₂ : ∫ s in (-R)..0, gain d m v s G = -∫ s in (0:ℝ)..R, gain d m (-v) s G := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := R) fun s => gain d m v s G
      rw [neg_zero] at this
      rw [← this,← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have h₄ := gain_neg (d := d) (m := m) v (-s) G
      rw [neg_neg] at h₄
      change _ = -gain d m (-v) s G
      rw [h₄,neg_neg]
    have e₃ : ∫ s in (-R)..0, 2*s = -R^2 := by
      rw [intervalIntegral.integral_const_mul,integral_id]; ring
    rw [e₂,e₃]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals ((cg H).intervalIntegrable (-R) 0)
    ((cg H).intervalIntegrable 0 R),h₃]
  have h₄ : setMean d m (fun U => (∑ i ∈ U, v i)^2) =
      setMean d m (fun U => (max (∑ i ∈ U, v i) 0)^2)+
        setMean d m (fun U => (max (-∑ i ∈ U, v i) 0)^2) := by
    rw [← setMean_add]; congr 1; funext U
    rcases le_total 0 (∑ i ∈ U, v i) with h₅ | h₅
    · rw [max_eq_left h₅,max_eq_right (by linarith)]; ring
    · rw [max_eq_right h₅,max_eq_left (by linarith)]; ring
  rw [h₄]
  have b₁ := (abs_le.mp h₁).2; have b₂ := (abs_le.mp h₂).2
  linarith

end WindowHomogeneous
