module

public import Chord.TiltDerivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Limiting probabilities of a bounded random variable tilted toward
one side of a cutoff. The argument at the lower limit permits a boundary atom. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Chord

theorem tiltedProbability_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {B : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B) {A : Set Ω} (hA : MeasurableSet A) (s : ℝ) :
    tiltedProbability P Z A s + tiltedProbability P Z Aᶜ s = 1 := by
  have hi := integrable_exp_of_ae_bounded hZ hB s
  have hp := mgf_pos hi
  unfold tiltedProbability
  rw [← add_div]
  change ((∫ y in A, Real.exp (s*Z y) ∂P) + ∫ y in Aᶜ, Real.exp (s*Z y) ∂P) /
    (∫ y, Real.exp (s*Z y) ∂P) = _
  rw [integral_add_compl hA hi]
  exact div_self hp.ne'

theorem tiltedProbability_tendsto_atBot_zero_cutoff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {B : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B)
    (hp : 0 < P.real {y | Z y ≤ 0}) :
    Tendsto (tiltedProbability P Z {y | Z y ≤ 0}) atBot (𝓝 1) := by
  let A := {y | Z y ≤ 0}
  have hA : MeasurableSet A := measurableSet_le hZ measurable_const
  have hD : Tendsto (mgf Z (P.restrict Aᶜ)) atBot (𝓝 0) := by
    have hz : (∫ _y : Ω, (0 : ℝ) ∂P.restrict Aᶜ) = 0 := integral_zero _ _
    rw [← hz]
    unfold mgf
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun t =>
        (Real.measurable_exp.comp (measurable_const.mul hZ)).aestronglyMeasurable
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem (μ := P) hA.compl] with y hy
      have hz : 0 < Z y := lt_of_not_ge hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hz.le)
    · exact integrable_const 1
    · filter_upwards [ae_restrict_mem (μ := P) hA.compl] with y hy
      have hz : 0 < Z y := lt_of_not_ge hy
      exact Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hz).2 tendsto_id)
  have hd : Tendsto (tiltedProbability P Z Aᶜ) atBot (𝓝 0) := by
    have hup : Tendsto (fun t => mgf Z (P.restrict Aᶜ) t / P.real A) atBot (𝓝 0) := by
      simpa using hD.div_const (P.real A)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact Eventually.of_forall fun _ => div_nonneg mgf_nonneg mgf_nonneg
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have hi := integrable_exp_of_ae_bounded hZ.aemeasurable hB t
      have h₁ : P.real A ≤ mgf Z (P.restrict A) t := by
        rw [← measureReal_restrict_apply_univ]
        have hz : (∫ _y, (1 : ℝ) ∂P.restrict A) = (P.restrict A).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_one]
        rw [← hz]
        change (∫ _y, (1 : ℝ) ∂P.restrict A) ≤ ∫ y, Real.exp (t*Z y) ∂P.restrict A
        apply integral_mono_ae (integrable_const _) hi.integrableOn
        filter_upwards [ae_restrict_mem (μ := P) hA] with y hy
        exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos ht hy)
      have he := integral_add_compl hA hi
      have hm : P.real A ≤ mgf Z P t := by
        change mgf Z (P.restrict A) t + mgf Z (P.restrict Aᶜ) t = mgf Z P t at he
        rw [← he]
        exact h₁.trans (le_add_of_nonneg_right mgf_nonneg)
      exact div_le_div_of_nonneg_left mgf_nonneg hp hm
  have he : tiltedProbability P Z A = fun s => 1 - tiltedProbability P Z Aᶜ s := by
    funext s
    linarith only [tiltedProbability_compl hZ.aemeasurable hB hA s]
  rw [he]
  simpa using tendsto_const_nhds.sub hd

theorem tiltedProbability_add_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (A : Set Ω) (c s : ℝ) :
    tiltedProbability P (fun y => Z y+c) A s = tiltedProbability P Z A s := by
  simp only [tiltedProbability, mgf_add_const]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

theorem tiltedProbability_tendsto_atBot {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {B b : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B)
    (hp : 0 < P.real {y | Z y ≤ b}) :
    Tendsto (tiltedProbability P Z {y | Z y ≤ b}) atBot (𝓝 1) := by
  let Y (y : Ω) := Z y + -b
  have hY : Measurable Y := hZ.add measurable_const
  have hb : ∀ᵐ y ∂P, |Y y| ≤ B+|b| := by
    filter_upwards [hB] with y hy
    dsimp [Y]
    rw [← sub_eq_add_neg]
    exact (abs_sub _ _).trans (by linarith only [hy])
  have hA : {y | Y y ≤ 0} = {y | Z y ≤ b} := by
    ext y
    change Z y + -b ≤ 0 ↔ Z y ≤ b
    rw [← sub_eq_add_neg, sub_nonpos]
  have h := tiltedProbability_tendsto_atBot_zero_cutoff hY hb (hA ▸ hp)
  rw [hA] at h
  convert h using 1
  exact funext fun s => (tiltedProbability_add_const P Z _ (-b) s).symm

theorem tiltedProbability_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {B b : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B)
    (hp : P.real {y | Z y ≤ b} < 1) :
    Tendsto (tiltedProbability P Z {y | Z y ≤ b}) atTop (𝓝 0) := by
  let A := {y | Z y ≤ b}
  let C (n : ℕ) := {y | b+1/(n+1 : ℝ) ≤ Z y}
  have hA : MeasurableSet A := measurableSet_le hZ measurable_const
  have hUnion : (⋃ n, C n) = Aᶜ := by
    ext y
    rw [Set.mem_iUnion]
    change (∃ n : ℕ, b+1/(n+1 : ℝ) ≤ Z y) ↔ ¬ Z y ≤ b
    constructor
    · rintro ⟨n, hn⟩
      have hpos : 0 < 1/(n+1 : ℝ) := by positivity
      linarith only [hn, hpos]
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h))
      exact ⟨n, by linarith only [hn]⟩
  have hpos : 0 < P (⋃ n, C n) := by
    rw [hUnion]
    have h : 0 < P.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; exact sub_pos.mpr hp
    exact pos_iff_ne_zero.mpr fun he => h.ne' (by simp [measureReal_def, he])
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos.ne'
  let c := b+1/(n+1 : ℝ)
  have hn' : 0 < P.real (C n) := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hb : ∀ᵐ y ∂P, |(-Z) y| ≤ B := by simpa only [Pi.neg_apply, abs_neg] using hB
  have hC : {y | (-Z) y ≤ -c} = C n := by
    ext y
    change -Z y ≤ -c ↔ c ≤ Z y
    exact neg_le_neg_iff
  have hlimit := tiltedProbability_tendsto_atBot hZ.neg hb (b := -c) (hC ▸ hn')
  rw [hC] at hlimit
  have hminus : Tendsto (fun t => tiltedProbability P Z (C n) t) atTop (𝓝 1) := by
    have h := hlimit.comp (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot)
    simpa only [Function.comp_def, tiltedProbability, mgf_neg, neg_neg] using h
  have hupper : Tendsto (fun t => 1-tiltedProbability P Z (C n) t) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hminus
  have hCn : MeasurableSet (C n) := measurableSet_le measurable_const hZ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun _ => div_nonneg mgf_nonneg mgf_nonneg
  · apply Eventually.of_forall
    intro t
    have hi := integrable_exp_of_ae_bounded hZ.aemeasurable hB t
    have hsub : A ⊆ (C n)ᶜ := by
      intro y hy hy'
      change Z y ≤ b at hy
      change c ≤ Z y at hy'
      have hlt : b < c := lt_add_of_pos_right b (by positivity)
      linarith only [hy, hy', hlt]
    have hmono : tiltedProbability P Z A t ≤ tiltedProbability P Z (C n)ᶜ t := by
      apply div_le_div_of_nonneg_right _ mgf_nonneg
      exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (ae_of_all _ fun _ hy => hsub hy)
    linarith only [hmono, tiltedProbability_compl hZ.aemeasurable hB hCn t]

end Chord
