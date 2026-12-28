module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.PriceSectionAverage
public import Joined.PriceSectionSelectThresholds
public import Joined.PriceSectionVector

@[expose] public section

/-! Selecting a random section with a small directional mean. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem priceSphereLaw_integral_id (n : ℕ) : (∫ x : Vec n, x ∂priceSphereLaw n) = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := Vec n)
  have h := (priceSphereLaw_invariant e).integral_comp
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding (fun x : Vec n => x)
  change (∫ x : Vec n, -x ∂priceSphereLaw n) = (∫ x : Vec n, x ∂priceSphereLaw n) at h
  rw [integral_neg] at h
  let m := ∫ x : Vec n, x ∂priceSphereLaw n
  have hz : m+m = 0 := by
    have h' : -m = m := h
    calc m+m = -m+m := congrArg (fun x => x+m) h'.symm
         _ = 0 := neg_add_cancel m
  have ht : (2:ℝ) • m = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

def priceSectionVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (φ : E → ℝ) (g : Fin n → E) : Vec n :=
  ∫ x, φ (priceSectionValue x g) • x ∂priceSphereLaw n

set_option maxHeartbeats 1100000 in
theorem price_centered_section_select {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n q : ℕ} (hn : 0 < n) (φ : E → ℝ) (ψ : Fin q → E → ℝ)
    (H A η c : ℝ) (hH : 2 ≤ H) (hA : 1 ≤ A) (hη : 0 < η) (hc : 0 < c)
    (hφ : Measurable φ) (hψ : ∀ j, Measurable (ψ j))
    (hφB : ∀ x, 0 ≤ φ x ∧ φ x ≤ H) (hψB : ∀ j x, |ψ j x| ≤ A*H)
    (hMass : ∫ x, φ x ∂stdGaussian E = 1)
    (hScore : ∀ j, 2*η ≤ ∫ x, ψ j x ∂stdGaussian E)
    (hLin : ∀ y : E, ∫ x, φ x * ⟪y,x⟫ ∂stdGaussian E = 0)
    (hS : let U := H^2*Real.sqrt (1/(n:ℝ))
      let V := (H+1)^2*Real.sqrt ((1/(n:ℝ))*(3/(n*(n+2))))
      U/(η/(8*A))^2+(q:ℝ)*(A^2*U/(η/8)^2)+V/c^2 < 1) :
    ∃ g : Fin n → E, |priceSectionAverage φ g-1| ≤ η/(8*A) ∧
      (∀ j, (15/8)*η ≤ priceSectionAverage (ψ j) g) ∧ ‖priceSectionVector φ g‖ ≤ c := by
  let μ := Measure.pi (fun _ : Fin n => stdGaussian E)
  let σ := priceSphereLaw n
  let U := H^2*Real.sqrt (1/(n:ℝ))
  let V := (H+1)^2*Real.sqrt ((1/(n:ℝ))*(3/(n*(n+2))))
  have hφa (x : E) : |φ x| ≤ H := by rw [abs_of_nonneg (hφB x).1]; exact (hφB x).2
  have hμφ := priceSectionAverage_bounded (n := n) φ hφ H hφa
  have hμψ (j : Fin q) := priceSectionAverage_bounded (n := n) (ψ j) (hψ j) (A*H) (hψB j)
  have hLP {F : (Fin n → E) → ℝ} (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
      MemLp F 2 μ :=
    (memLp_top_of_bound hF.aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hB x)).mono_exponent le_top
  have hBound {F : E → ℝ} (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
      (∫ x, F x ^ 2 ∂stdGaussian E) ≤ B^2 := by
    have hB₀ := (abs_nonneg (F 0)).trans (hB 0)
    have hi : Integrable (fun x => F x^2) (stdGaussian E) :=
      (integrable_const (B^2)).mono' (hF.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
    have h := integral_mono hi (integrable_const (B^2)) fun x => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  let φ₀ (x : E) := φ x-1
  have hφ₀ : Measurable φ₀ := hφ.sub measurable_const
  have hφ₀B (x : E) : |φ₀ x| ≤ H+1 := by
    have h := abs_sub (φ x) 1
    rw [abs_one] at h
    exact h.trans (add_le_add_left (hφa x) 1)
  have hφI : Integrable φ (stdGaussian E) :=
    (integrable_const H).mono' hφ.aestronglyMeasurable (ae_of_all _ hφa)
  have hφ₀Mass : ∫ x, φ₀ x ∂stdGaussian E = 0 := by
    rw [show φ₀ = fun x => φ x-1 from rfl,integral_sub hφI (integrable_const _),hMass]
    simp
  have hφ₀Lin (y : E) : ∫ x, φ₀ x*⟪y,x⟫ ∂stdGaussian E = 0 := by
    let F (x : E) := ⟪y,x⟫
    have hF : Integrable F (stdGaussian E) :=
      (innerSL ℝ y).integrable_comp IsGaussian.integrable_id
    have hF₀ : ∫ x, F x ∂stdGaussian E = 0 := by
      rw [show (∫ x, F x ∂stdGaussian E) = (innerSL ℝ y) (∫ x : E, x ∂stdGaussian E) from
        ((innerSL ℝ y).integral_comp_comm (IsGaussian.integrable_id (μ := stdGaussian E))),integral_id_stdGaussian,map_zero]
    have hFi : Integrable (fun x => φ x*F x) (stdGaussian E) :=
      hF.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ fun x => hφa x)
    simp_rw [φ₀,sub_mul,one_mul]
    change ∫ x, φ x*F x-F x ∂stdGaussian E = _
    rw [integral_sub hFi hF,hF₀,sub_zero]
    exact hLin y
  have hVec {g : Fin n → E} : priceSectionVector φ₀ g = priceSectionVector φ g := by
    have hξ : Integrable (fun x : Vec n => x) σ := by
      apply (integrable_const 1).mono' (by fun_prop)
      filter_upwards [priceSphereLaw_ae_unit hn] with x hx
      exact hx.le
    have hυ : Integrable (fun x => φ (priceSectionValue x g) • x) σ := by
      have hm : Measurable (fun x : Vec n => φ (priceSectionValue x g)) :=
        hφ.comp (priceSection_measurable.comp (measurable_const.prodMk measurable_id))
      apply (integrable_const H).mono' (hm.aestronglyMeasurable.smul (by fun_prop))
      filter_upwards [priceSphereLaw_ae_unit hn] with x hx
      change ‖φ (priceSectionValue x g) • x‖ ≤ H
      simpa only [norm_smul,Real.norm_eq_abs,hx,mul_one] using hφa (priceSectionValue x g)
    unfold priceSectionVector
    simp_rw [φ₀,sub_smul,one_smul]
    rw [integral_sub hυ hξ,priceSphereLaw_integral_id,sub_zero]
  have hVecMeas : Measurable (fun g : Fin n → E => ‖priceSectionVector φ g‖) := by
    have h₁ : Measurable (fun p : (Fin n → E) × Vec n => φ (priceSectionValue p.2 p.1)) :=
      hφ.comp priceSection_measurable
    exact (h₁.stronglyMeasurable.smul (by fun_prop : StronglyMeasurable Prod.snd)
      |>.integral_prod_right').measurable.norm
  have hVecBound (g : Fin n → E) : ‖priceSectionVector φ g‖ ≤ H := by
    unfold priceSectionVector
    have h := norm_integral_le_of_norm_le_const (μ := σ)
      (f := fun x => φ (priceSectionValue x g) • x) (C := H) (by
      filter_upwards [priceSphereLaw_ae_unit hn] with x hx
      change ‖φ (priceSectionValue x g) • x‖ ≤ H
      simpa only [norm_smul,Real.norm_eq_abs,hx,mul_one] using hφa (priceSectionValue x g))
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using h
  have hVI : Integrable (fun g : Fin n → E => ‖priceSectionVector φ g‖^2) μ := by
    apply (integrable_const (H^2)).mono' (hVecMeas.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hVecBound g) 2
  have hV : (∫ g : Fin n → E, ‖priceSectionVector φ g‖^2 ∂μ) ≤ V := by
    have h := price_section_vector_variance (n := n) hn φ₀ hφ₀ (H+1) (by linarith) hφ₀B hφ₀Mass hφ₀Lin
    change (∫ g : Fin n → E, ‖priceSectionVector φ₀ g‖^2 ∂μ) ≤ _ at h
    simp_rw [hVec] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hBound hφ₀ (H+1) hφ₀B) (Real.sqrt_nonneg _))
  apply price_section_select_thresholds μ (priceSectionAverage φ) (fun g => ‖priceSectionVector φ g‖)
    (fun j => priceSectionAverage (ψ j)) A η U V c (by linarith) hη hc
    (hLP hμφ.1 H hμφ.2) (fun j => hLP (hμψ j).1 (A*H) (hμψ j).2) hVI
  · rwa [priceSectionAverage_expectation hn φ hφ H hφa]
  · intro j
    rw [priceSectionAverage_expectation hn (ψ j) (hψ j) (A*H) (hψB j)]
    exact hScore j
  · exact (priceSectionAverage_variance hn φ hφ H hφa).trans
      (mul_le_mul_of_nonneg_right (hBound hφ H hφa) (Real.sqrt_nonneg _))
  · intro j
    refine (priceSectionAverage_variance hn (ψ j) (hψ j) (A*H) (hψB j)).trans ?_
    have h := mul_le_mul_of_nonneg_right (hBound (hψ j) (A*H) (hψB j)) (Real.sqrt_nonneg (1/(n:ℝ)))
    convert h using 1
    unfold U
    ring
  · exact hV
  · exact hS

end Diffuse
