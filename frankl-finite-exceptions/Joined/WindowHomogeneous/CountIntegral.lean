module

public import Joined.WindowHomogeneous.CountMean
public import Joined.WindowHomogeneous.SecondMoment
public import Joined.WindowHomogeneous.WindowIntegral

@[expose] public section

/-! (16.4) jointly with the count: `∫p(s)E_s[F(L,A)]ds = E[F∫p(s)B_s ds]+O(τ‖F‖₂)`. -/

namespace WindowHomogeneous

open Finset WindowMerge Filter MeasureTheory
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d]

theorem finalMean_continuous (v : Fin N → ℝ) (F : ℕ → (RowPos d m ≃ Fin N) → ℝ) :
    Continuous fun s => finalMean d m v s F := by
  have := pathMean_continuous (d := d) (m := m) v fun n _ p' => F n p'
  simpa only [pathMean_final] using this

theorem cnt_continuous {G : ℕ → Finset (Fin N) → ℝ → ℝ} (hG : ∀ n U, Continuous (G n U)) :
    Continuous fun s => cntMean d m fun n U => G n U s := by
  unfold cntMean setMean arrMean
  exact continuous_finsetSum _ fun n _ => continuous_const.mul
    ((continuous_finsetSum _ fun p _ => hG _ _).div_const _)

theorem cnt_integral {G : ℕ → Finset (Fin N) → ℝ → ℝ} (hG : ∀ n U, Continuous (G n U))
    (a b : ℝ) : ∫ s in a..b, cntMean d m (fun n U => G n U s) =
      cntMean d m fun n U => ∫ s in a..b, G n U s := by
  unfold cntMean setMean arrMean
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun p _ => (hG _ _).intervalIntegrable _ _]
  · intro n _
    exact Continuous.intervalIntegrable (continuous_const.mul
      ((continuous_finsetSum _ fun p _ => hG _ _).div_const _)) _ _

theorem cnt_abs_le [Nonempty (RowPos d m ≃ Fin N)] (F : ℕ → Finset (Fin N) → ℝ) :
    cntMean d m (fun n U => |F n U|) ≤ Real.sqrt (cntMean d m fun n U => (F n U)^2) := by
  have h := cntMean_cauchy (d := d) (m := m) (fun n U => |F n U|) fun _ _ => 1
  have h₁ : cntMean d m (fun (_ : ℕ) (_ : Finset (Fin N)) => (1:ℝ)) = 1 := by
    rw [cntMean_one fun _ => (1:ℝ),setMean_const]
  simp only [mul_one,sq_abs,one_pow,h₁,Real.sqrt_one] at h
  exact (le_abs_self _).trans h

theorem tail_part {v : Fin N → ℝ} {τ R : ℝ} (h : RowScores d m N v τ) (hR : 0 ≤ R)
    {U : Finset (Fin N)} (hV : |∑ i ∈ U, v i| ≤ 1) {p : ℝ → ℝ} (hp : Continuous p)
    (hp₁ : ∀ s, |p s| ≤ 1+|s|) :
    |(∫ s in (-R)..R, p s*rowTilt d v s U)-∫ s, p s*rowTilt d v s U| ≤
      Real.exp (-R^2/8)*(Real.exp 10*∫ s : ℝ, Real.exp (-(1/8)*s^2)) := by
  have ct : Continuous fun s => p s*rowTilt d v s U := hp.mul (rowTilt_continuous v U)
  have hmaj (s : ℝ) : |p s*rowTilt d v s U| ≤ (1+|s|)*Real.exp (2*|s|-s^2/2) := by
    have ht : 0 < rowTilt d v s U := Real.exp_pos _
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul (hp₁ s) (rowTilt_le h s hV) ht.le (by positivity)
  have hi : Integrable fun s => p s*rowTilt d v s U := by
    refine (gauss_integrable.const_mul (Real.exp 10)).mono' ct.aestronglyMeasurable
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
    _ = _ := by rw [integral_const_mul,integral_const_mul]

theorem count_integral {R₀ : ℝ} (hR₀ : 4 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ F : ℕ → Finset (Fin N) → ℝ, (∀ n U, 1 < |∑ i ∈ U, v i| → F n U = 0) →
      ∀ p : ℝ → ℝ, Continuous p → (∀ s, |p s| ≤ 1+|s|) →
      |(∫ s in (-winR R₀ τ)..winR R₀ τ, p s*finalMean d m v s fun n q => F n (referencePool q))-
          cntMean d m fun n U => F n U*∫ s, p s*rowTilt d v s U| ≤
        C*τ*Real.sqrt (cntMean d m fun n U => (F n U)^2) := by
  obtain ⟨C₁,hC₁,key⟩ := count_window R₀
  set K := ∫ s : ℝ, Real.exp (-(1/8)*s^2) with hK
  have hK₀ : 0 ≤ K := integral_nonneg fun s => (Real.exp_pos _).le
  set c₁ : ℝ := (15).factorial*Real.exp 10 with hc₁
  have hc₁' : 0 < c₁ := by positivity
  refine ⟨1+C₁*c₁*K+Real.exp 10*K,by
    have : 0 ≤ C₁*c₁*K+Real.exp 10*K := by positivity
    linarith,?_⟩
  filter_upwards [key,self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with τ hk hτ hτ₁ d m N _ v h F hF p hp hp₁
  have hτ₀ : 0 < τ := hτ
  have := h.nonempty
  have hRe := winR_exp hR₀ hτ₀ hτ₁.2
  have hR : 0 ≤ winR R₀ τ := by unfold winR; positivity
  have hk' := fun s hs => hk h s hs F hF
  clear hk key
  generalize winR R₀ τ = R at *
  set S := Real.sqrt (cntMean d m fun n U => (F n U)^2) with hS
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have cG (n : ℕ) (U : Finset (Fin N)) : Continuous fun s => F n U*(p s*rowTilt d v s U) :=
    continuous_const.mul (hp.mul (rowTilt_continuous v U))
  have cM := cnt_continuous (d := d) (m := m) cG
  have cL : Continuous fun s => p s*finalMean d m v s fun n q => F n (referencePool q) :=
    hp.mul (finalMean_continuous (d := d) (m := m) v fun n q => F n (referencePool q))
  have h₂ := cnt_integral (d := d) (m := m) cG (-R) R
  simp only [intervalIntegral.integral_const_mul] at h₂
  have h₁ : |(∫ s in (-R)..R, p s*finalMean d m v s fun n q => F n (referencePool q))-
      ∫ s in (-R)..R, cntMean d m fun n U => F n U*(p s*rowTilt d v s U)| ≤
      C₁*c₁*K*(τ*S) := by
    rw [← intervalIntegral.integral_sub (cL.intervalIntegrable _ _) (cM.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    calc _ ≤ ∫ s in (-R)..R, C₁*c₁*(τ*S)*Real.exp (-(1/8)*s^2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((cL.sub cM).abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          have e₁ : cntMean d m (fun n U => F n U*(p s*rowTilt d v s U)) =
              p s*cntMean d m fun n U => F n U*rowTilt d v s U := by
            rw [← cntMean_mul]; congr 1; funext n U; ring
          change |p s*finalMean d m v s (fun n q => F n (referencePool q))-_| ≤ _
          rw [e₁,← mul_sub,abs_mul]
          refine (mul_le_mul (hp₁ s) (hk' s (abs_le.mpr hs)) (abs_nonneg _)
            (by positivity)).trans ?_
          have := mul_le_mul_of_nonneg_left (poly_exp s) (by positivity : 0 ≤ C₁*(τ*S))
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
      _ = C₁*c₁*(τ*S)*∫ s in (-R)..R, Real.exp (-(1/8)*s^2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C₁*c₁*(τ*S)*K := mul_le_mul_of_nonneg_left (interval_gauss hR) (by positivity)
      _ = _ := by ring
  rw [h₂] at h₁
  have h₃ : |cntMean d m (fun n U => F n U*∫ s in (-R)..R, p s*rowTilt d v s U)-
      cntMean d m (fun n U => F n U*∫ s, p s*rowTilt d v s U)| ≤ Real.exp 10*K*(τ*S) := by
    rw [← cntMean_sub]
    refine (cntMean_abs (G := fun n U => (τ*(Real.exp 10*K))*|F n U|) fun n U => ?_).trans ?_
    · rw [← mul_sub,abs_mul]
      by_cases hV : 1 < |∑ i ∈ U, v i|
      · rw [hF n U hV]; simp
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ((tail_part h hR (not_lt.mp hV) hp hp₁).trans ?_)
          (abs_nonneg _)
        refine mul_le_mul_of_nonneg_right (hRe.trans ?_) (by positivity)
        nlinarith [hτ₁.2]
    · rw [cntMean_mul]
      refine (mul_le_mul_of_nonneg_left (cnt_abs_le F) (by positivity)).trans (le_of_eq ?_)
      ring
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans ?_)
  have : 0 ≤ τ*S := by positivity
  linarith

end WindowHomogeneous
