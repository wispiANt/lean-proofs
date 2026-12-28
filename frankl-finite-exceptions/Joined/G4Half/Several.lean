module

public import Joined.G4Half.ScoreLip
public import Joined.G4Half.Split
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Lower bound for the probability that `m` rows with small negative correlation lie in one set. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- `1/(m+1)`. -/
noncomputable def rh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

/-- Common part. -/
noncomputable def cpart (m : ℕ) (z : Fin m → E) (k : Fin m) : E :=
  z k - ((1 - √(rh m)) / m) • ∑ j, z j

/-- The rows: common part and independent noise of variance `1/(m+1)`. -/
noncomputable def srow (m : ℕ) (ω : (Fin m → E) × (Fin m → E)) (k : Fin m) : E :=
  cpart m ω.1 k + √(rh m) • ω.2 k

lemma rh_pos : 0 < rh m := by unfold rh; positivity

lemma rh_mul : (1 - rh m) = m * rh m := by
  have : (0 : ℝ) < m + 1 := by positivity
  unfold rh; field_simp; ring

lemma isFam_cpart (hm : 1 ≤ m) (k : Fin m) :
    IsFam (Measure.pi fun _ : Fin m ↦ stdGaussian E) (fun (_ : Unit) z ↦ cpart m z k)
      (fun _ _ ↦ 1 - rh m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine isFam_pi.comb (fun _ j ↦ (if j = k then 1 else 0) - (1 - √(rh m)) / m) (fun _ z ↦ ?_)
    (fun _ _ ↦ ?_)
  · simp only [cpart, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum]
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e : ∀ x : Fin m, ((if x = k then (1 : ℝ) else 0) - (1 - √(rh m)) / m) *
        ((if x = k then 1 else 0) - (1 - √(rh m)) / m) =
        (if x = k then 1 - 2 * ((1 - √(rh m)) / m) else 0) + ((1 - √(rh m)) / m) ^ 2 := by
      intro x; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : √(rh m) ^ 2 = rh m := sq_sqrt rh_pos.le
    have h1 := rh_mul (m := m)
    have : (m : ℝ) * (1 - 2 * ((1 - √(rh m)) / m) + m * ((1 - √(rh m)) / m) ^ 2) =
        m * (1 - rh m) := by
      have e1 : (m : ℝ) * (1 - 2 * ((1 - √(rh m)) / m) + m * ((1 - √(rh m)) / m) ^ 2) =
          m - 1 + √(rh m) ^ 2 := by field_simp; ring
      rw [e1, hs]; linarith
    exact (mul_left_cancel₀ hm0.ne' this).symm

lemma isFam_smid (hm : 1 ≤ m) :
    IsFam ((Measure.pi fun _ : Fin m ↦ stdGaussian E).prod (Measure.pi fun _ ↦ stdGaussian E))
      (fun (_ : Unit) ω ↦ (-(1 / 2) : ℝ) • ∑ k, srow m ω k) (fun _ _ ↦ (1 - rh m) / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine (isFam_pi.prod isFam_pi).comb (fun _ _ ↦ -(1 / 2) * √(rh m)) (fun _ ω ↦ ?_) (fun _ _ ↦ ?_)
  · have : ∑ k, srow m ω k = √(rh m) • (∑ k, ω.1 k + ∑ k, ω.2 k) := by
      simp only [srow, cpart, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hm0.ne']
      module
    rw [this]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum, smul_add,
      smul_smul]
  · have hs : √(rh m) * √(rh m) = rh m := mul_self_sqrt rh_pos.le
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_zero, zero_add]
    rw [rh_mul]
    linear_combination -(m : ℝ) / 2 * hs

/-- The exponent and the constant. -/
noncomputable def sevE (m : ℕ) : ℝ := m * (4 * (2 * m + 1))

/-- The constant. -/
noncomputable def sevC (m : ℕ) : ℝ := rexp (-(m * (4 * rexp m + 3)))

theorem several (hm : 1 ≤ m) {B : Set E} (hB : MeasurableSet B) (h0 : 0 < (stdGaussian E).real B)
    (h1 : (stdGaussian E).real B < 1) :
    sevC m * (stdGaussian E).real B ^ sevE m ≤
      ((Measure.pi fun _ : Fin m ↦ stdGaussian E).prod (Measure.pi fun _ ↦ stdGaussian E)).real
        {ω | ∀ k, srow m ω k ∈ B} := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ := rh_pos (m := m)
  have hρ1 : 0 < 1 - rh m := by rw [rh_mul]; positivity
  set p := (stdGaussian E).real B with hp
  set μ := Measure.pi fun _ : Fin m ↦ stdGaussian E with hμ
  set w : E → ℝ := fun x ↦ score B (rh m) (√(1 - rh m) • x) with hw
  have hL := lipschitz_score hB h0 h1 hρ (√(1 - rh m))
  set L := Real.toNNReal ((√(rh m))⁻¹ * |√(1 - rh m)|) with hLd
  have hL2 : (L : ℝ) ^ 2 = m := by
    rw [hLd, Real.coe_toNNReal _ (by positivity), mul_pow, sq_abs, inv_pow, sq_sqrt hρ.le,
      sq_sqrt hρ1.le, rh_mul]; field_simp
  -- mean of `Phi ∘ w`
  have hmean : ∫ x, Phi (w x) ∂(stdGaussian E) = p := by
    have hc : √(1 - rh m) ^ 2 ≤ 1 := by rw [sq_sqrt hρ1.le]; linarith
    have hc2 : √(1 - √(1 - rh m) ^ 2) = √(rh m) := by rw [sq_sqrt hρ1.le]; congr 1; ring
    have hs := (isPair_basic (E := E) hc).snd
    rw [hc2] at hs
    have hi : Integrable (fun q : E × E ↦ ind B (√(1 - rh m) • q.1 + √(rh m) • q.2))
        ((stdGaussian E).prod (stdGaussian E)) := integrable_sign
      ((measurable_ind hB).comp (by fun_prop)) fun q ↦ by
        rw [abs_of_nonneg (ind_nonneg B _)]; exact ind_le_one B _
    have h2 : ∫ q : E × E, ind B (√(1 - rh m) • q.1 + √(rh m) • q.2)
        ∂((stdGaussian E).prod (stdGaussian E)) = p := by
      have h3 := integral_map (μ := (stdGaussian E).prod (stdGaussian E)) (f := ind B)
        hs.aemeasurable (measurable_ind hB).aestronglyMeasurable
      rw [hs.map_eq] at h3
      rw [hp, ← integral_indicator_one hB]
      exact h3.symm
    rw [← h2, integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hw]
    rw [Phi_score hB h0 h1 hρ, ← heat_ind hB]; rfl
  obtain ⟨li, lge⟩ := mean_log_ge hL h0 hmean
  rw [hL2] at lge
  -- the probability as an integral over the common part
  set W : (Fin m → E) → ℝ := fun z ↦ ∑ k, log (Phi (score B (rh m) (cpart m z k))) with hW
  have hcm : ∀ k, Measurable fun z : Fin m → E ↦ cpart m z k := fun k ↦ by unfold cpart; fun_prop
  have hsm : Measurable (score B (rh m)) := by
    have := (lipschitz_score hB h0 h1 hρ 1).continuous.measurable
    simpa using this
  have hlm : Measurable fun x : E ↦ log (Phi (score B (rh m) x)) :=
    (continuous_Phi.measurable.comp hsm).log
  have hlaw : ∀ k, (Measure.map (fun z : Fin m → E ↦ cpart m z k) μ) =
      (stdGaussian E).map (fun x ↦ √(1 - rh m) • x) := by
    intro k
    have h2 := (isFam_cpart (E := E) hm k).map_eq (isFam_scale hρ1.le)
    have h3 := congrArg (Measure.map fun q : Unit → E ↦ q ()) h2
    rw [Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ ↦ hcm k),
      Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ ↦ by fun_prop)] at h3
    exact h3
  have hsc : Measurable fun x : E ↦ √(1 - rh m) • x := by fun_prop
  have hk : ∀ k, Integrable (fun z ↦ log (Phi (score B (rh m) (cpart m z k)))) μ ∧
      ∫ z, log (Phi (score B (rh m) (cpart m z k))) ∂μ =
        ∫ x, log (Phi (w x)) ∂(stdGaussian E) := by
    intro k
    constructor
    · have h2 : Integrable (fun x : E ↦ log (Phi (score B (rh m) x)))
          ((stdGaussian E).map (fun x ↦ √(1 - rh m) • x)) :=
        (integrable_map_measure hlm.aestronglyMeasurable hsc.aemeasurable).2 li
      rw [← hlaw k] at h2
      exact (integrable_map_measure hlm.aestronglyMeasurable (hcm k).aemeasurable).1 h2
    · rw [← integral_map (hcm k).aemeasurable hlm.aestronglyMeasurable, hlaw k,
        integral_map hsc.aemeasurable hlm.aestronglyMeasurable]
  have hWi : Integrable W μ := integrable_finsetSum _ fun k _ ↦ (hk k).1
  have hWe : ∀ z, rexp (W z) = ∏ k, Phi (score B (rh m) (cpart m z k)) := by
    intro z; rw [hW, exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ exp_log (Phi_pos _)
  have hWm : Measurable W := Finset.measurable_sum _ fun k _ ↦ hlm.comp (hcm k)
  have hWei : Integrable (fun z ↦ rexp (W z)) μ := integrable_sign hWm.exp fun z ↦ by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    exact Finset.sum_nonpos fun k _ ↦ log_nonpos (Phi_pos _).le (Phi_lt_one _).le
  have hJ : rexp (∫ z, W z ∂μ) ≤ ∫ z, rexp (W z) ∂μ :=
    convexOn_exp.map_integral_le (μ := μ) (f := W) continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hWi hWei
  have hWv : ∫ z, W z ∂μ = m * ∫ x, log (Phi (w x)) ∂(stdGaussian E) := by
    rw [hW, integral_finsetSum _ fun k _ ↦ (hk k).1]
    simp [(hk _).2]
  have hset : MeasurableSet {ω : (Fin m → E) × (Fin m → E) | ∀ k, srow m ω k ∈ B} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ hB.preimage ?_
    unfold srow
    exact ((hcm k).comp measurable_fst).add
      (((measurable_pi_apply k).comp measurable_snd).const_smul _)
  have hprob : (μ.prod μ).real {ω | ∀ k, srow m ω k ∈ B} = ∫ z, rexp (W z) ∂μ := by
    have hi : Integrable ({ω : (Fin m → E) × (Fin m → E) | ∀ k, srow m ω k ∈ B}.indicator
        (1 : (Fin m → E) × (Fin m → E) → ℝ)) (μ.prod μ) := (integrable_const (1 : ℝ)).indicator hset
    rw [← integral_indicator_one hset, integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hWe]
    have h2 : ∀ x : Fin m → E, indicator {ω : (Fin m → E) × (Fin m → E) | ∀ k, srow m ω k ∈ B}
        (1 : (Fin m → E) × (Fin m → E) → ℝ) (z, x) = ∏ k, ind B (cpart m z k + √(rh m) • x k) := by
      intro x
      by_cases hx : ∀ k, srow m (z, x) k ∈ B
      · rw [indicator_of_mem (by exact hx)]
        refine (Finset.prod_eq_one fun k _ ↦ ?_).symm
        exact indicator_of_mem (show cpart m z k + √(rh m) • x k ∈ B from hx k) _
      · rw [indicator_of_notMem (by exact hx)]
        push Not at hx
        obtain ⟨k, hk⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem
          (show cpart m z k + √(rh m) • x k ∉ B from hk) _)).symm
    refine (integral_congr_ae (Eventually.of_forall h2)).trans ?_
    rw [integral_fintype_prod_eq_prod (fun k (x : E) ↦ ind B (cpart m z k + √(rh m) • x))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Phi_score hB h0 h1 hρ, ← heat_ind hB]; rfl
  rw [hprob]
  refine le_trans ?_ hJ
  rw [hWv, rpow_def_of_pos h0, sevC, ← exp_add, exp_le_exp, sevE]
  have := mul_le_mul_of_nonneg_left lge hm0.le
  linarith

end HalfBound
