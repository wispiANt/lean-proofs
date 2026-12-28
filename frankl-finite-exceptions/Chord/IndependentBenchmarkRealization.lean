module

public import Chord.IndependentWeightedBernoulli
public import Chord.FiniteBenchmarkStrict
public import Chord.BernoulliQuota

@[expose] public section

/-! Realize the benchmark candidates by independent Bernoulli trials. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem independentLowerTail_bernoulli_const {d k : ℕ} (hk : k ≤ d) (p : I)
    {w : Fin d → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (hw₁ : ∀ i, w i = 1)
    {b : ℝ} (hb₀ : (k : ℝ) ≤ b) (hb₁ : b < (k : ℝ)+1) :
    independentLowerTail (fun i => weightedBernoulliUnit p (hw i)) b = binCDF d k p := by
  let μ := Ber((1 : ℝ),0,p)
  have hBern : ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ) := by
    change ∀ᵐ y ∂Ber((1 : ℝ),0,p), y ∈ ({0,1} : Set ℝ)
    rw [bernoulliMeasure_def]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (by simp) _⟩
  have hMean : (∫ y, y ∂μ) = p := by
    rw [show μ = Ber((1 : ℝ),0,p) from rfl,← twoPointLaw_eq_bernoulli,
      twoPointLaw_integral 0 1 (toNNReal p) (show toNNReal p ≤ 1 from p.2.2)]
    simp
  have hS := iidSumLaw_eq_binomial d μ p hBern hMean
  have he : independentLowerTail (fun i => weightedBernoulliUnit p (hw i)) b =
      (iidSumLaw d μ).real (Iic b) := by
    rw [iidSumLaw,map_measureReal_apply (measurable_iidSum d) measurableSet_Iic]
    unfold independentLowerTail
    have hM (i : Fin d) : (weightedBernoulliUnit p (hw i)).measure = μ := by
      change Ber(w i,0,p) = Ber(1,0,p)
      rw [hw₁]
    simp_rw [hM]
    rfl
  rw [he,hS]
  exact lowerTail_binomial hk p hb₀ hb₁

theorem benchmark_attained_independent {d : ℕ} {c x : ℝ} (hc : 1 ≤ c)
    (hx : x ∈ Ioo 0 (d : ℝ)) :
    ∃ (m : Fin d → ℝ) (μ : ∀ i, UnitLaw (m i)) (b : ℝ), b ∈ Icc 0 (d : ℝ) ∧
      x ≤ (∑ i, m i)-c*b ∧ independentLowerTail μ b = V d c (x/c) := by
  have hc₀ := zero_lt_one.trans_le hc
  have hl := div_pos hx.1 hc₀
  have hd : 0 < (d : ℝ) := hx.1.trans hx.2
  have he : c*(x/c) = x := mul_div_cancel₀ _ hc₀.ne'
  have hV : 0 < V d c (x/c) := V_pos_of_deficit_lt_dim hc hl (by rw [he]; exact hx.2)
  obtain ⟨k,hkd,hk,hwin⟩ := exists_maximizing_candidate hc hl hV
  let u := c*((k : ℝ)+x/c)/(d : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [u]; positivity,
    (div_le_one hd).mpr hk.le⟩
  let p : I := ⟨u,hu⟩
  let μ (i : Fin d) := weightedBernoulliUnit p (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hm : (d : ℝ)*u = x+c*k := by
    dsimp [u]
    rw [mul_div_cancel₀ _ hd.ne',mul_add,he,add_comm]
  refine ⟨fun _ => (u*1),μ,k,⟨Nat.cast_nonneg _,Nat.cast_le.mpr hkd.le⟩,?_ ,?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hm,add_sub_cancel_right]
  · rw [independentLowerTail_bernoulli_const (w := fun _ => 1) hkd.le p _ (fun _ => rfl) le_rfl
      (lt_add_one _)]
    exact hwin

end Chord
