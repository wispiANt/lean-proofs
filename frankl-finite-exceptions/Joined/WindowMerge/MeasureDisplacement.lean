module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Joined.WindowMerge.GaussianDisplacementMoment

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

/-- Cauchy--Schwarz on an arbitrary measurable displacement shell.
The fourth-power bound only uses the shell mass and the global eighth
moment of an envelope on that shell. -/
theorem measurable_shell_fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (shell : Ω → Fin n) (hm : Measurable shell)
    (f : Ω → ℝ≥0∞) (A : Fin n → Ω → ℝ≥0∞) (hA : ∀ i, Measurable (A i))
    (hpoint : ∀ x, f x ≤ A (shell x) x)
    (P M : Fin n → ℝ≥0∞) (hP : ∀ i, μ (shell ⁻¹' {i}) ≤ P i)
    (hM : ∀ i, (∫⁻ x, A i x ^ (2:ℕ) ∂μ) ≤ M i) :
    (∫⁻ x, f x ∂μ) ≤ ∑ i, (P i)^(1/2:ℝ)*(M i)^(1/2:ℝ) := by
  let G (i : Fin n) := (shell ⁻¹' {i}).indicator (fun _ => (1:ℝ≥0∞))
  have hmeas (i : Fin n) : MeasurableSet (shell ⁻¹' {i}) := hm (measurableSet_singleton _)
  have hG (i : Fin n) : Measurable (G i) := measurable_const.indicator (hmeas i)
  have hpart (x : Ω) : f x ≤ ∑ i, G i x*A i x := by
    classical
    have he : (∑ i, G i x*A i x) = A (shell x) x := by
      simp [G,Set.indicator,ite_mul]
    rw [he]
    exact hpoint x
  refine (lintegral_mono hpart).trans ?_
  rw [lintegral_finsetSum (f := fun i x => G i x*A i x) _ (fun i _ => (hG i).mul (hA i))]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num,by norm_num⟩
  have he (x : Ω) : G i x ^ (2:ℝ) = G i x := by
    by_cases hx : shell x ∈ ({i} : Set (Fin n)) <;> simp [G,Set.indicator,hx]
  have hGi : (∫⁻ x, G i x ∂μ) = μ (shell ⁻¹' {i}) := by
    dsimp only [G]
    rw [lintegral_indicator (hmeas i),lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hAi (x : Ω) : (A i x)^(2:ℝ) = (A i x)^(2:ℕ) := by exact_mod_cast ENNReal.rpow_natCast (A i x) 2
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hG i).aemeasurable (hA i).aemeasurable
  simp_rw [he,hGi,hAi] at h
  refine h.trans (mul_le_mul' ?_ ?_)
  · exact ENNReal.rpow_le_rpow (hP i) (by norm_num)
  · exact ENNReal.rpow_le_rpow (hM i) (by norm_num)

theorem measurable_displacement_fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (Θ : Ω → ℝ) (D : Ω → ℝ → ℝ) (A : Fin (n+1) → Ω → ℝ)
    (hΘm : Measurable Θ) (hAm : ∀ i, Measurable (A i))
    (hΘ : ∀ x, |Θ x| ≤ n)
    (hpoint : ∀ i : Fin (n+1), ∀ x, |Θ x| ≤ i.val → |D x (Θ x)| ≤ A i x)
    (P M : Fin (n+1) → ℝ≥0∞)
    (hP : ∀ i, μ {x | (i.val:ℝ)-1 ≤ |Θ x|} ≤ P i)
    (hM : ∀ i, (∫⁻ x, ENNReal.ofReal ((A i x)^8) ∂μ) ≤ M i) :
    (∫⁻ x, ENNReal.ofReal (|D x (Θ x)|^4) ∂μ) ≤ ∑ i, (P i)^(1/2:ℝ)*(M i)^(1/2:ℝ) := by
  let shell (x : Ω) : Fin (n+1) :=
    ⟨⌈|Θ x|⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (hΘ x))⟩
  have hce : Measurable (fun x => ⌈|Θ x|⌉₊) := Nat.measurable_ceil.comp (continuous_abs.measurable.comp hΘm)
  have hm : Measurable shell := by
    intro S _
    have he : shell ⁻¹' S = (fun x => ⌈|Θ x|⌉₊) ⁻¹' (Fin.val '' S) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_image]
      exact ⟨fun hx => ⟨shell x,hx,rfl⟩,fun ⟨i,hi,he⟩ => (show i = shell x from Fin.ext he) ▸ hi⟩
    rw [he]
    exact hce (Set.to_countable _).measurableSet
  refine measurable_shell_fourth μ shell hm _ (fun i x => ENNReal.ofReal ((A i x)^4))
    (fun i => ((hAm i).pow_const 4).ennreal_ofReal) ?_ P M ?_ ?_
  · intro x
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (hpoint (shell x) x (Nat.le_ceil _)) _)
  · intro i
    refine (measure_mono fun x hx => ?_).trans (hP i)
    have he : shell x = i := hx
    have h := Nat.ceil_lt_add_one (abs_nonneg (Θ x))
    change (i.val:ℝ)-1 ≤ |Θ x|
    rw [← he]
    change (⌈|Θ x|⌉₊:ℝ)-1 ≤ |Θ x|
    linarith
  · intro i
    have he (x : Ω) : (ENNReal.ofReal ((A i x)^4))^2 = ENNReal.ofReal ((A i x)^8) := by
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (A i x)^4),← pow_mul]
    simp_rw [he]
    exact hM i
/-- Gaussian-tailed random reads on arbitrary measurable path spaces. -/
theorem measurable_gaussian_displacement_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (Θ : Ω → ℝ) (D : Ω → ℝ → ℝ) (A : Fin (n+1) → Ω → ℝ)
    (hΘm : Measurable Θ) (hAm : ∀ i, Measurable (A i))
    (hΘ : ∀ x, |Θ x| ≤ n)
    (hpoint : ∀ i : Fin (n+1), ∀ x, |Θ x| ≤ i.val → |D x (Θ x)| ≤ A i x)
    (C E c τ : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hP : ∀ u ≥ 0, μ {x | u ≤ |Θ x|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2)))
    (hM : ∀ i, (∫⁻ x, ENNReal.ofReal ((A i x)^8) ∂μ) ≤
      ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12)) :
    (∫⁻ x, ENNReal.ofReal (|D x (Θ x)|^4) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  let P (k : Fin (n+1)) := C*Real.exp c*Real.exp (-c*((k.val : ℝ)-1)^2)
  let V (k : Fin (n+1)) := E*τ^4*(1+(k.val : ℝ))^12
  have hPb (k : Fin (n+1)) :
      μ {x | (k.val:ℝ)-1 ≤ |Θ x|} ≤ ENNReal.ofReal (P k) := by
    by_cases hk : k.val = 0
    · have he : {x | (k.val:ℝ)-1 ≤ |Θ x|} = {x | 0 ≤ |Θ x|} := by
        ext x
        simp [hk,show (-1:ℝ) ≤ |Θ x| by linarith only [abs_nonneg (Θ x)]]
      rw [he]
      have h := hP 0 le_rfl
      have he' : P k = C*Real.exp (-c*0^2) := by
        simp only [P,hk,Nat.cast_zero,zero_sub,neg_one_sq,mul_one,zero_pow two_ne_zero,mul_zero,Real.exp_zero]
        rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      rwa [he']
    · have hk' : 0 ≤ (k.val : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk))
      refine (hP _ hk').trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [P]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp_iff.mpr hc.le)) hC
  refine (measurable_displacement_fourth μ n Θ D A hΘm hAm hΘ hpoint
    (fun k => ENNReal.ofReal (P k)) (fun k => ENNReal.ofReal (V k)) hPb hM).trans ?_
  have hterm (k : Fin (n+1)) :
      (ENNReal.ofReal (P k))^(1/2:ℝ)*(ENNReal.ofReal (V k))^(1/2:ℝ) =
        ENNReal.ofReal (Real.sqrt (P k*V k)) := by
    have hP₀ : 0 ≤ P k := by dsimp [P]; positivity
    have hV₀ : 0 ≤ V k := by dsimp [V]; positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hP₀ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hV₀ (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hP₀ _),← Real.mul_rpow hP₀ hV₀,
      Real.sqrt_eq_rpow]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he (k : Fin (n+1)) :
      Real.sqrt (P k*V k) = Real.sqrt (C*Real.exp c*E)*τ^2*
        ((1+(k.val : ℝ))^6*Real.exp (-(c/2)*((k.val : ℝ)-1)^2)) := by
    let x : ℝ := k.val
    have hx : 0 ≤ 1+x := by positivity
    dsimp [P,V]
    rw [show C*Real.exp c*Real.exp (-c*((k.val : ℝ)-1)^2)*
      (E*τ^4*(1+(k.val : ℝ))^12) =
        (C*Real.exp c*E)*(τ^4*((1+x)^12*Real.exp (-c*(x-1)^2))) by dsimp [x]; ring]
    rw [Real.sqrt_mul (by positivity : 0 ≤ C*Real.exp c*E),
      Real.sqrt_mul (pow_nonneg hτ 4),Real.sqrt_mul (pow_nonneg hx 12),
      show τ^4=(τ^2)^2 by ring, Real.sqrt_sq (sq_nonneg τ),
      show (1+x)^12=((1+x)^6)^2 by ring, Real.sqrt_sq (pow_nonneg hx 6), ← Real.exp_half]
    rw [show (-c*(x-1)^2)/2 = -(c/2)*(x-1)^2 by ring]
    dsimp only [x]
    ring
  simp only [he,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (gaussian_shell_sum n c hc)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg τ))

/-- A middle-row error is the sum of its two edge errors, each
evaluated at a possibly dependent displacement. -/
theorem measurable_two_edge_error_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ) (hFm : Measurable F) (hGm : Measurable G)
    (B C : ℝ≥0∞)
    (hF : (∫⁻ x, ENNReal.ofReal (|F x|^4) ∂μ) ≤ B)
    (hG : (∫⁻ x, ENNReal.ofReal (|G x|^4) ∂μ) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (|F x+G x|^4) ∂μ) ≤ 8*(B+C) := by
  have hpt (x : Ω) : |F x+G x|^4 ≤ 8*(|F x|^4+|G x|^4) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (F x) (G x)) 4
    have hprod : 0 ≤ (|F x|-|G x|)^2*(7*|F x|^2+10*|F x| * |G x|+7*|G x|^2) := by positivity
    exact h.trans (by nlinarith only [hprod])
  have hFmm : Measurable (fun x => ENNReal.ofReal (|F x|^4)) :=
    ((continuous_abs.measurable.comp hFm).pow_const 4).ennreal_ofReal
  have hGmm : Measurable (fun x => ENNReal.ofReal (|G x|^4)) :=
    ((continuous_abs.measurable.comp hGm).pow_const 4).ennreal_ofReal
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
  have he (x : Ω) : ENNReal.ofReal (8*(|F x|^4+|G x|^4)) =
      (8:ℝ≥0∞)*(ENNReal.ofReal (|F x|^4)+ENNReal.ofReal (|G x|^4)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ)),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  simp_rw [he]
  change (∫⁻ x, 8*((fun x => ENNReal.ofReal (|F x|^4))+
      (fun x => ENNReal.ofReal (|G x|^4))) x ∂μ) ≤ _
  rw [lintegral_const_mul _ (hFmm.add hGmm)]
  change 8*(∫⁻ x, ENNReal.ofReal (|F x|^4)+ENNReal.ofReal (|G x|^4) ∂μ) ≤ _
  rw [lintegral_add_left hFmm]
  exact mul_le_mul' le_rfl (add_le_add hF hG)

end
end WindowMerge
