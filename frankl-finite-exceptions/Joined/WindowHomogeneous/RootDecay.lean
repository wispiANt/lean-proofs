module

public import Joined.WindowHomogeneous.CutoffExists
public import Joined.WindowHomogeneous.ThresholdMoment
public import Joined.WindowHomogeneous.WindowIntegral

@[expose] public section

/-! Decay of `E_s e²` for the difference `e` of a test and the threshold, with a small factor. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

theorem narrow_integrable : Integrable fun s : ℝ => Real.exp (-(1/32)*s^2) :=
  integrable_exp_neg_mul_sq (by norm_num)

/-- `(E e²)^{1/4}`. -/
noncomputable def root (d m : ℕ) (e : Finset (Fin N) → ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (setMean d m fun U => (e U)^2))

/-- `√(E_s e²) ≤ C e^{-s²/16}(E e²)^{1/4}` for `e` supported on `|V| ≤ 1`. -/
theorem root_decay (R₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ → ∀ s : ℝ,
      |s| ≤ winR R₀ τ → ∀ e : Finset (Fin N) → ℝ, (∀ U, |e U| ≤ 1) →
      (∀ U, 1 < |∑ i ∈ U, v i| → e U = 0) →
      (1+|s|)*Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2) ≤
        C*Real.exp (-(1/32)*s^2)*root d m e := by
  obtain ⟨C₁,hC₁,key⟩ := density_window R₀
  set c₁ : ℝ := (15).factorial*Real.exp 10 with hc₁
  have hc₁' : 0 < c₁ := by positivity
  refine ⟨1+Real.exp 8*Real.sqrt (2*C₁*c₁),by
    have : 0 ≤ Real.exp 8*Real.sqrt (2*C₁*c₁) := by positivity
    linarith,?_⟩
  filter_upwards [key,self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with τ hk hτ hτ₁ d m N _ v h s hs e he hs₁
  have hτ₀ : 0 < τ := hτ
  have := h.nonempty
  have he₂ (U : Finset (Fin N)) : (e U)^2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (he U)
  set q := setMean d m (fun U => (e U)^2) with hq
  have hq₀ : 0 ≤ q := setMean_nonneg fun U => sq_nonneg _
  have hq₁ : q ≤ 1 := (setMean_mono he₂).trans_eq (setMean_const _)
  set ρ := Real.sqrt q with hρ
  have hρ₀ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hqρ : q ≤ ρ := Real.le_sqrt_of_sq_le (by nlinarith)
  have h₁ := (abs_le.mp (hk h s hs (fun U => (e U)^2) fun U hU => by
    simp [hs₁ U hU])).2
  have h₂ : Real.sqrt (setMean d m fun U => ((e U)^2)^2) ≤ ρ :=
    Real.sqrt_le_sqrt (setMean_mono fun U => by nlinarith [sq_nonneg (e U),he₂ U])
  have h₃ : setMean d m (fun U => (e U)^2*rowTilt d v s U) ≤ Real.exp (2*|s|-s^2/2)*q := by
    rw [← setMean_mul]
    refine setMean_mono fun U => ?_
    by_cases hV : 1 < |∑ i ∈ U, v i|
    · rw [hs₁ U hV]; simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (rowTilt_le h s (not_lt.mp hV)) (sq_nonneg _)
  have ha := abs_nonneg s
  set E := Real.exp (2*|s|-s^2/2) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have h₄ : rowMean d m v (rowRate d) s (fun U => (e U)^2) ≤
      2*C₁*c₁*Real.exp (-(1/8)*s^2)*ρ := by
    have p₁ : (1:ℝ) ≤ (1+|s|)^14 := one_le_pow₀ (by linarith)
    have p₂ : (1+|s|)^14 ≤ (1+|s|)^15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have p₃ : C₁*(1+|s|)^14*E*τ*Real.sqrt (setMean d m fun U => ((e U)^2)^2) ≤
        C₁*(1+|s|)^15*E*1*ρ := by
      gcongr; exact hτ₁.2.le
    have p₄ : E*q ≤ C₁*(1+|s|)^15*E*ρ := by
      have : 1 ≤ C₁*(1+|s|)^15 := one_le_mul_of_one_le_of_one_le hC₁ (p₁.trans p₂)
      have h₅ := mul_le_mul_of_nonneg_left hqρ hE₀.le
      have h₆ := mul_le_mul_of_nonneg_right this (mul_nonneg hE₀.le hρ₀)
      linarith
    have p₅ := mul_le_mul_of_nonneg_left (poly_exp s) (by positivity : 0 ≤ 2*C₁*ρ)
    rw [← hE,← hc₁] at p₅
    clear_value E c₁
    calc _ ≤ 2*C₁*ρ*((1+|s|)^15*E) := by linarith
      _ ≤ _ := p₅
      _ = _ := by ring
  have h₅ : Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2) ≤
      Real.sqrt (2*C₁*c₁)*Real.exp (-(1/16)*s^2)*Real.sqrt ρ := by
    refine (Real.sqrt_le_sqrt h₄).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
    congr 2
    have : Real.exp (-(1/8)*s^2) = Real.exp (-(1/16)*s^2)^2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this,Real.sqrt_sq (Real.exp_pos _).le]
  have h₆ : (1+|s|)*Real.exp (-(1/16)*s^2) ≤ Real.exp 8*Real.exp (-(1/32)*s^2) := by
    calc _ ≤ Real.exp |s| *Real.exp (-(1/16)*s^2) := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp |s|]) (Real.exp_pos _).le
      _ = Real.exp (|s|+-(1/16)*s^2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (8+-(1/32)*s^2) := Real.exp_le_exp.mpr (by
          rw [← sq_abs s]; nlinarith [sq_nonneg (|s|-16)])
      _ = _ := Real.exp_add _ _
  change _ ≤ _*Real.sqrt ρ
  have hσ := Real.sqrt_nonneg ρ
  have hκ := Real.sqrt_nonneg (2*C₁*c₁)
  calc _ ≤ (1+|s|)*(Real.sqrt (2*C₁*c₁)*Real.exp (-(1/16)*s^2)*Real.sqrt ρ) :=
        mul_le_mul_of_nonneg_left h₅ (by linarith)
    _ = Real.sqrt (2*C₁*c₁)*Real.sqrt ρ*((1+|s|)*Real.exp (-(1/16)*s^2)) := by ring
    _ ≤ Real.sqrt (2*C₁*c₁)*Real.sqrt ρ*(Real.exp 8*Real.exp (-(1/32)*s^2)) :=
        mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ ≤ _ := by
        have : 0 ≤ Real.exp (-(1/32)*s^2)*Real.sqrt ρ := by positivity
        nlinarith

theorem root_integral {R C ρ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    ∫ s in (-R)..R, C*Real.exp (-(1/32)*s^2)*ρ ≤
      C*(∫ s : ℝ, Real.exp (-(1/32)*s^2))*ρ := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hρ
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral narrow_integrable (.of_forall fun s => (Real.exp_pos _).le)

end WindowHomogeneous
