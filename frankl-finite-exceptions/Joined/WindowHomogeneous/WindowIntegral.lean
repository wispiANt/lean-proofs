module

public import Joined.WindowHomogeneous.Cutoff
public import Joined.WindowHomogeneous.PoolWindow

@[expose] public section

/-! (16.4): `∫p(s)E_sF ds = E[F∫p(s)B_s ds]+O(τ‖F‖₂+τ²)` for `|p(s)| ≤ 1+|s|`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter MeasureTheory
open scoped BigOperators Topology

theorem poly_exp (s : ℝ) : (1+|s|)^15*Real.exp (2*|s|-s^2/2) ≤
    (15).factorial*Real.exp 10*Real.exp (-(1/8)*s^2) := by
  have hs := abs_nonneg s
  have h₁ := Real.pow_div_factorial_le_exp (1+|s|) (by linarith) 15
  rw [div_le_iff₀ (by positivity)] at h₁
  calc _ ≤ (Real.exp (1+|s|)*(15).factorial)*Real.exp (2*|s|-s^2/2) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = (15).factorial*Real.exp (1+3*|s|-s^2/2) := by
        rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ (15).factorial*Real.exp (10+-(1/8)*s^2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [← sq_abs s]; nlinarith [sq_nonneg (|s|-4)]
    _ = _ := by rw [Real.exp_add]; ring

theorem out_exp {R s : ℝ} (hR : 0 ≤ R) (hs : R ≤ |s|) :
    (1+|s|)*Real.exp (2*|s|-s^2/2) ≤
      Real.exp (-R^2/8)*(Real.exp 10*Real.exp (-(1/8)*s^2)) := by
  have h₁ : 1+|s| ≤ Real.exp |s| := by linarith [Real.add_one_le_exp |s|]
  calc _ ≤ Real.exp |s| *Real.exp (2*|s|-s^2/2) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = Real.exp (3*|s|-s^2/2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-R^2/8+(10+-(1/8)*s^2)) := by
        refine Real.exp_le_exp.mpr ?_
        have : R^2 ≤ |s|^2 := pow_le_pow_left₀ hR hs 2
        rw [← sq_abs s]; nlinarith [sq_nonneg (|s|-6)]
    _ = _ := by rw [Real.exp_add,Real.exp_add]

theorem gauss_integrable : Integrable fun s : ℝ => Real.exp (-(1/8)*s^2) :=
  integrable_exp_neg_mul_sq (by norm_num)

theorem interval_gauss {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in (-R)..R, Real.exp (-(1/8)*s^2) ≤ ∫ s : ℝ, Real.exp (-(1/8)*s^2) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral gauss_integrable (.of_forall fun s => (Real.exp_pos _).le)

variable {d m N : ℕ} [NeZero d]

theorem rowTilt_continuous (v : Fin N → ℝ) (U : Finset (Fin N)) :
    Continuous fun s => rowTilt d v s U := by unfold rowTilt tilt; fun_prop

theorem winR_exp {R₀ τ : ℝ} (hR₀ : 4 ≤ R₀) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    Real.exp (-(winR R₀ τ)^2/8) ≤ τ^2 := by
  have hl : 0 ≤ Real.log (1/τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
  unfold winR
  rw [mul_pow,Real.sq_sqrt hl]
  have h₁ : τ^2 = Real.exp (-(2*Real.log (1/τ))) := by
    rw [one_div,Real.log_inv,mul_neg,neg_neg,two_mul,Real.exp_add,Real.exp_log hτ,pow_two]
  rw [h₁]
  refine Real.exp_le_exp.mpr ?_
  have : 16 ≤ R₀^2 := by nlinarith
  nlinarith

theorem window_integral {R₀ : ℝ} (hR₀ : 4 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ F : Finset (Fin N) → ℝ, (∀ U, |F U| ≤ 1) → (∀ U, 1 < |∑ i ∈ U, v i| → F U = 0) →
      ∀ p : ℝ → ℝ, Continuous p → (∀ s, |p s| ≤ 1+|s|) →
      |(∫ s in (-winR R₀ τ)..winR R₀ τ, p s*rowMean d m v (rowRate d) s F)-
          setMean d m fun U => F U*∫ s, p s*rowTilt d v s U| ≤
        C*(τ*Real.sqrt (setMean d m fun U => (F U)^2)+τ^2) := by
  obtain ⟨C₁,hC₁,key⟩ := density_window R₀
  set K := ∫ s : ℝ, Real.exp (-(1/8)*s^2) with hK
  have hK₀ : 0 ≤ K := integral_nonneg fun s => (Real.exp_pos _).le
  set c₁ : ℝ := (15).factorial*Real.exp 10 with hc₁
  have hc₁' : 0 < c₁ := by positivity
  have hle : Real.exp 10 ≤ c₁ := le_mul_of_one_le_left (Real.exp_pos _).le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 15))
  refine ⟨1+C₁*c₁*K,by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C₁) hc₁'.le) hK₀],?_⟩
  filter_upwards [key,self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with τ hk hτ hτ₁ d m N _ v h F hF₁ hF p hp hp₁
  have hτ₀ : 0 < τ := hτ
  have := h.nonempty
  set R := winR R₀ τ with hRdef
  have hR : 0 ≤ R := by rw [hRdef]; unfold winR; positivity
  set S := Real.sqrt (setMean d m fun U => (F U)^2) with hS
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have ct (U : Finset (Fin N)) : Continuous fun s => p s*rowTilt d v s U :=
    hp.mul (rowTilt_continuous v U)
  have cM : Continuous fun s => setMean d m fun U => F U*rowTilt d v s U := by
    unfold setMean arrMean
    refine Continuous.div_const (continuous_finsetSum _ fun q _ => ?_) _
    exact continuous_const.mul (rowTilt_continuous v _)
  have h₁ : |(∫ s in (-R)..R, p s*rowMean d m v (rowRate d) s F)-
      ∫ s in (-R)..R, p s*setMean d m fun U => F U*rowTilt d v s U| ≤ C₁*c₁*K*(τ*S) := by
    have e : (∫ s in (-R)..R, p s*rowMean d m v (rowRate d) s F)-
        (∫ s in (-R)..R, p s*setMean d m fun U => F U*rowTilt d v s U) =
        ∫ s in (-R)..R, (p s*rowMean d m v (rowRate d) s F-
          p s*setMean d m fun U => F U*rowTilt d v s U) :=
      (intervalIntegral.integral_sub
        ((hp.mul (rowMean_continuous v F)).intervalIntegrable _ _)
        ((hp.mul cM).intervalIntegrable _ _)).symm
    rw [e]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    calc _ ≤ ∫ s in (-R)..R, C₁*c₁*(τ*S)*Real.exp (-(1/8)*s^2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((hp.mul (rowMean_continuous v F)).sub (hp.mul cM)).abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          rw [← mul_sub,abs_mul]
          have hk₁ := hk h s (abs_le.mpr hs) F hF
          refine (mul_le_mul (hp₁ s) hk₁ (abs_nonneg _) (by positivity)).trans ?_
          have := mul_le_mul_of_nonneg_left (poly_exp s)
            (by positivity : 0 ≤ C₁*(τ*S))
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
      _ = C₁*c₁*(τ*S)*∫ s in (-R)..R, Real.exp (-(1/8)*s^2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C₁*c₁*(τ*S)*K := mul_le_mul_of_nonneg_left (interval_gauss hR) (by positivity)
      _ = _ := by ring
  have h₂ : (∫ s in (-R)..R, p s*setMean d m fun U => F U*rowTilt d v s U) =
      setMean d m fun U => F U*∫ s in (-R)..R, p s*rowTilt d v s U := by
    unfold setMean arrMean
    simp only [mul_div_assoc',mul_sum]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
    · congr 1; refine sum_congr rfl fun q _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by ring
    · intro q _
      exact Continuous.intervalIntegrable
        (hp.mul (continuous_const.mul (rowTilt_continuous v _))) _ _
  have h₃ : |(setMean d m fun U => F U*∫ s in (-R)..R, p s*rowTilt d v s U)-
      setMean d m fun U => F U*∫ s, p s*rowTilt d v s U| ≤ c₁*K*τ^2 := by
    rw [← setMean_sub]
    refine (setMean_abs (G := fun _ => c₁*K*τ^2) fun U => ?_).trans
      (le_of_eq (setMean_const _))
    rw [← mul_sub,abs_mul]
    by_cases hV : 1 < |∑ i ∈ U, v i|
    · rw [hF U hV]; simp; positivity
    have hV₁ := not_lt.mp hV
    refine (mul_le_of_le_one_left (abs_nonneg _) (hF₁ U)).trans ?_
    have hmaj (s : ℝ) : |p s*rowTilt d v s U| ≤ (1+|s|)*Real.exp (2*|s|-s^2/2) := by
      have ht : 0 < rowTilt d v s U := Real.exp_pos _
      rw [abs_mul,abs_of_pos ht]
      exact mul_le_mul (hp₁ s) (rowTilt_le h s hV₁) ht.le (by positivity)
    have hi : Integrable fun s => p s*rowTilt d v s U := by
      refine (gauss_integrable.const_mul (Real.exp 10)).mono' (ct U).aestronglyMeasurable
        (.of_forall fun s => ?_)
      have := (hmaj s).trans (out_exp le_rfl (abs_nonneg s))
      simpa using this
    have h₄ : (∫ s, p s*rowTilt d v s U)-(∫ s in (-R)..R, p s*rowTilt d v s U) =
        ∫ s in (Set.Ioc (-R) R)ᶜ, p s*rowTilt d v s U := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_add_compl measurableSet_Ioc hi]; ring
    rw [abs_sub_comm,h₄]
    calc _ ≤ ∫ s in (Set.Ioc (-R) R)ᶜ, |p s*rowTilt d v s U| := abs_integral_le_integral_abs
      _ ≤ ∫ s in (Set.Ioc (-R) R)ᶜ,
          Real.exp (-R^2/8)*(Real.exp 10*Real.exp (-(1/8)*s^2)) := by
          refine setIntegral_mono_on hi.abs.integrableOn
            ((gauss_integrable.const_mul _).const_mul _).integrableOn
            measurableSet_Ioc.compl fun s hs => ?_
          refine (hmaj s).trans (out_exp hR ?_)
          by_contra hc
          have := abs_lt.mp (not_le.mp hc)
          exact hs ⟨this.1,this.2.le⟩
      _ ≤ ∫ s, Real.exp (-R^2/8)*(Real.exp 10*Real.exp (-(1/8)*s^2)) :=
          setIntegral_le_integral ((gauss_integrable.const_mul _).const_mul _)
            (.of_forall fun s => by positivity)
      _ = Real.exp (-R^2/8)*(Real.exp 10*K) := by
          rw [integral_const_mul,integral_const_mul]
      _ ≤ τ^2*(c₁*K) := mul_le_mul (winR_exp hR₀ hτ₀ hτ₁.2)
          (mul_le_mul_of_nonneg_right hle hK₀) (by positivity) (sq_nonneg _)
      _ = _ := by ring
  rw [h₂] at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans ?_)
  have q₀ : 0 ≤ c₁*K := by positivity
  have q₁ : c₁*K ≤ C₁*c₁*K := by nlinarith
  have q₂ := mul_le_mul_of_nonneg_right q₁ (sq_nonneg τ)
  have q₃ : 0 ≤ τ*S+τ^2 := by positivity
  nlinarith

end WindowHomogeneous
