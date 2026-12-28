module

public import BoundProof.Bounded45.PoissonLimitLaw
public import BoundProof.Bounded45.WeightedEmpirical
public import BoundProof.Bounded45.WeightedSamplingLimit
public import BoundProof.Bounded45.WeightedSamplingMoments
public import BoundProof.Bounded45.Rounding
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

/-! The finite weighted diagonal for diverging deficit. The mass bound and
the Laplace transform approximation are applied before taking a limit. -/

namespace Bounded45

open Filter Finset MeasureTheory LastStretch
open scoped Topology ENNReal BigOperators

private noncomputable def weightedRoundingTest : C(WeightUnit, ℝ) :=
  ⟨fun w => min 1 ((1 - (w : ℝ)) / max (w : ℝ) (1 / 2)),
    continuous_const.min ((continuous_const.sub continuous_subtype_val).div
      (continuous_subtype_val.max continuous_const) fun w =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne')⟩

private theorem weightedRoundingTest_mul (w : WeightUnit) :
    (w : ℝ) * weightedRoundingTest w = |(w : ℝ) - roundedWeight w| := by
  rw [weight_rounding_loss w.2.1 w.2.2]
  change (w : ℝ) * min 1 ((1 - (w : ℝ)) / max (w : ℝ) (1 / 2)) = min (w : ℝ) (1 - w)
  by_cases h : (w : ℝ) ≤ 1 / 2
  · rw [max_eq_right h, min_eq_left, mul_one, min_eq_left (by linarith)]
    rw [one_le_div (by norm_num)]
    linarith
  · have hpos : 0 < (w : ℝ) := by linarith
    rw [max_eq_left (le_of_not_ge h), min_eq_right, mul_div_cancel₀ _ hpos.ne',
      min_eq_right (by linarith)]
    rw [div_le_one hpos]
    linarith

set_option maxHeartbeats 1200000 in
theorem divergingEmpiricalLimit (hIP : InequalityIP.{0})
    {c L : ℝ} (hc : 1 < c) (hL : 0 < L) (hV : 0 < Chord.Vinf c L)
    {n d r t : ℕ → ℕ} (hn₀ : ∀ i, 0 < n i) (hr₀ : ∀ i, 0 < r i)
    (hdn : ∀ i, d i ≤ n i) (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hp : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 0))
    (hcseq : Tendsto (fun i => (r i : ℝ) * d i / n i) atTop (𝓝 c))
    (hLseq : Tendsto (fun i => (t i : ℝ) / r i) atTop (𝓝 L))
    (w : ℕ → ℕ → ℝ) (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1)
    (G : ℕ → Finset (Finset ℕ)) (hG : ∀ i, G i ⊆ (range (n i)).powersetCard (d i))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hden : ∀ i, (Chord.Vinf c L - 2 * ε i) * (n i).choose (d i) ≤ ((G i).card : ℝ))
    (htail : ∀ i X, X ∈ G i →
      (∑ x ∈ X, w i x) ≤ ((∑ x ∈ range (n i), w i x) - t i) / r i + ε i) :
    ∃ K : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i => (∑ x ∈ range (n (ψ i)), w (ψ i) x) / r (ψ i)) atTop (𝓝 (K + L)) ∧
      Tendsto (fun i => roundingError (w (ψ i)) (range (n (ψ i))) / r (ψ i)) atTop (𝓝 0) := by
  let V := Chord.Vinf c L
  let x i := (∑ j ∈ range (n i), w i j) / (r i : ℝ)
  let C i := (r i : ℝ) * d i / n i
  let Λ i := (t i : ℝ) / r i
  let ζ i := weightedEmpirical (n i) (r i) (w i) (hw i)
  let P i := weightedSampleLaw (n i) (d i) (w i)
  have (i : ℕ) : IsProbabilityMeasure (P i) := weightedSampleLaw_prob (hdn i) (w i)
  have hlimL : Tendsto (fun i => Λ i - ε i) atTop (𝓝 L) := by
    simpa only [Λ, sub_zero] using hLseq.sub hε
  have hlimV : Tendsto (fun i => V - 2 * ε i) atTop (𝓝 V) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hε.const_mul 2)
  have hc₁ : 1 < (1 + c) / 2 := by linarith
  let B : ℝ := (c + 1) / (V / 2 * (((1 + c) / 2) - 1) ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBbound : ∀ᶠ i in atTop, x i ≤ B := by
    filter_upwards [hlimL.eventually_const_le hL, hlimV.eventually_const_le
      (show V / 2 < V by linarith), hcseq.eventually_le_const (show c < c + 1 by linarith),
      hcseq.eventually_const_le (show (1 + c) / 2 < c by linarith)] with i hli hvi hci hcmin
    have hbase : 1 < C i := hc₁.trans_le hcmin
    have hvpos : 0 < V / 2 := by positivity
    have htail' (X) (hX : X ∈ G i) : ∑ j ∈ X, w i j ≤ x i - (Λ i - ε i) := by
      dsimp only [x, Λ]
      have h := htail i X hX
      rw [sub_div] at h
      linarith
    have hg : V / 2 * ((n i).choose (d i) : ℝ) ≤ (G i).card :=
      (mul_le_mul_of_nonneg_right hvi (Nat.cast_nonneg _)).trans (hden i)
    have hm := weightedMass_finite (hn₀ i) (hdn i) (hr₀ i) (w i) (fun j _ => hw i j)
      hbase (rfl : C i = _) hli hvpos (hG i) hg htail'
    refine hm.trans ?_
    dsimp [B]
    apply div_le_div₀ (by positivity : 0 ≤ c + 1) hci (by positivity)
    apply mul_le_mul_of_nonneg_left _ hvpos.le
    exact pow_le_pow_left₀ (sub_nonneg.mpr hc₁.le) (sub_le_sub_right hcmin 1) 2
  let pair (i : ℕ) := ((ζ i).mass, (ζ i).normalize)
  let bounds : Set (NNReal × ProbabilityMeasure WeightUnit) :=
    Set.Icc 0 (Real.toNNReal B) ×ˢ Set.univ
  have hcompact : IsCompact bounds := isCompact_Icc.prod isCompact_univ
  have hζB : ∃ᶠ i in atTop, pair i ∈ bounds := hBbound.frequently.mono fun i hi => by
    refine ⟨⟨zero_le, ?_⟩, Set.mem_univ _⟩
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hB, weightedEmpirical_mass]
    exact hi
  obtain ⟨Qpair, _, ψ, hψ, hpair⟩ := hcompact.tendsto_subseq' hζB
  let Q := Qpair.1 • Qpair.2.toFiniteMeasure
  have hζ : Tendsto (ζ ∘ ψ) atTop (𝓝 Q) := by
    have hP : Tendsto (fun i => (ζ (ψ i)).normalize) atTop (𝓝 Qpair.2) :=
      continuous_snd.continuousAt.tendsto.comp hpair
    have hmass : Tendsto (fun i => (ζ (ψ i)).mass) atTop (𝓝 Qpair.1) :=
      continuous_fst.continuousAt.tendsto.comp hpair
    have hdistr := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hP
    apply (hmass.smul hdistr).congr
    intro i
    exact (FiniteMeasure.self_eq_mass_smul_normalize _).symm
  have hvt := hψ.tendsto_atTop
  let Qr : Measure ℝ := (Q : Measure WeightUnit).map Subtype.val
  have hQr : ∀ᵐ x ∂Qr, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2
      (ae_of_all _ Subtype.property)
  have hmass : Tendsto (fun i => x (ψ i)) atTop (𝓝 (Qr.real Set.univ)) := by
    have hTest := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hζ)
      (BoundedContinuousFunction.const WeightUnit (1 : ℝ))
    have he : ((Q.mass : ℝ)) = Qr.real Set.univ := by
      change _ = (((Q : Measure WeightUnit).map Subtype.val) Set.univ).toReal
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
      rfl
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
      Function.comp_apply] at hTest
    change Tendsto (fun i => ((ζ (ψ i)).mass : ℝ)) atTop (𝓝 (Q.mass : ℝ)) at hTest
    simpa only [he, ζ, weightedEmpirical_mass, x] using hTest
  have hKernel (a : ℝ) : Tendsto (fun i =>
      ∫ z : WeightUnit, laplaceKernel a (z : ℝ) ∂(ζ (ψ i) : Measure WeightUnit))
      atTop (𝓝 (∫ z, laplaceKernel a z ∂Qr)) := by
    rw [show (∫ z, laplaceKernel a z ∂Qr) =
      ∫ z : WeightUnit, laplaceKernel a (z : ℝ) ∂(Q : Measure WeightUnit) from
        integral_map measurable_subtype_coe.aemeasurable (continuous_laplaceKernel a).aestronglyMeasurable]
    exact tendsto_laplaceKernel hζ a
  have hLap (k : ℕ) : Tendsto (fun i => Chord.laplace (P (ψ i)) k) atTop
      (𝓝 (Real.exp (-(c * ∫ z, laplaceKernel k z ∂Qr)))) := by
    let a : ℝ := k
    have hksum : Tendsto (fun i => (d (ψ i) : ℝ) / n (ψ i) *
        ∑ j ∈ range (n (ψ i)), (1 - Real.exp (-a * w (ψ i) j))) atTop
        (𝓝 (c * ∫ z, laplaceKernel a z ∂Qr)) := by
      apply ((hcseq.comp hvt).mul (hKernel a)).congr
      intro i
      simp only [ζ, weightedEmpirical_kernel, Function.comp_apply]
      have hrp : (r (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hr₀ _).ne'
      have hnp : (n (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hn₀ _).ne'
      field_simp [hrp, hnp]
    have hz : ∀ i j, 0 ≤ 1 - Real.exp (-a * w (ψ i) j) ∧ 1 - Real.exp (-a * w (ψ i) j) ≤ 1 := by
      intro i j
      have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ a by exact Nat.cast_nonneg k))
        (hw (ψ i) j).1
      exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr h), by linarith [Real.exp_nonneg (-a * w (ψ i) j)]⟩
    have h := weightedProduct_tendsto (hn.comp hvt) (hd.comp hvt)
      (Eventually.of_forall fun i => hdn (ψ i)) (hp.comp hvt)
      (Eventually.of_forall fun i j _ => hz i j) hksum
    apply h.congr
    intro i
    rw [show P (ψ i) = weightedSampleLaw (n (ψ i)) (d (ψ i)) (w (ψ i)) from rfl,
      weightedSampleLaw_laplace]
    apply avg_congr
    intro X _ _
    rw [mul_sum, Real.exp_sum]
    apply prod_congr rfl
    intro j _
    ring
  have ha : Tendsto (fun i => x (ψ i) - Λ (ψ i) + ε (ψ i)) atTop (𝓝 (Qr.real Set.univ - L)) := by
    simpa only [add_zero, Function.comp_apply] using
      (hmass.sub (hLseq.comp hvt)).add (hε.comp hvt)
  have hv : Tendsto (fun i => V - 2 * ε (ψ i)) atTop (𝓝 V) := hlimV.comp hvt
  have htail' (i : ℕ) : V - 2 * ε i ≤ (P i).real (Set.Iic (x i - Λ i + ε i)) := by
    rw [show P i = weightedSampleLaw (n i) (d i) (w i) from rfl, weightedSampleLaw_tail]
    have hsub : G i ⊆ ((range (n i)).powersetCard (d i)).filter
        (fun X => ∑ j ∈ X, w i j ≤ x i - Λ i + ε i) := by
      intro X hX
      exact mem_filter.mpr ⟨hG i hX, by simpa only [x, Λ, sub_div] using htail i X hX⟩
    have hchoose : (0 : ℝ) < (n i).choose (d i) := by exact_mod_cast Nat.choose_pos (hdn i)
    exact (le_div_iff₀ hchoose).2 ((hden i).trans (Nat.cast_le.mpr (card_le_card hsub)))
  obtain ⟨hunit, K, hK, _⟩ := poissonWeightedLimit Qr hQr hIP hc hL hV
    (fun i => weightedSampleLaw_nonneg _ _ _ (fun j => (hw (ψ i) j).1)) hLap ha hv
    (Eventually.of_forall fun i => htail' (ψ i))
  refine ⟨K, ψ, hψ, ?_, ?_⟩
  · simpa only [x, hK] using hmass
  · have hTest := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hζ)
      (BoundedContinuousFunction.mkOfCompact weightedRoundingTest)
    have hlim : (∫ z, weightedRoundingTest z ∂(Q : Measure WeightUnit)) = 0 := by
      have hq : ∀ᵐ z : WeightUnit ∂(Q : Measure WeightUnit), (z : ℝ) = 1 :=
        (ae_map_iff measurable_subtype_coe.aemeasurable
          (measurableSet_eq_fun measurable_id measurable_const)).1 hunit
      rw [← integral_zero WeightUnit ℝ]
      apply integral_congr_ae
      filter_upwards [hq] with z hz
      change min 1 ((1 - (z : ℝ)) / max (z : ℝ) (1 / 2)) = 0
      simp [hz]
    have hEq (i : ℕ) : (∫ x, weightedRoundingTest x ∂(ζ i : Measure WeightUnit)) =
        roundingError (w i) (range (n i)) / r i := by
      rw [weightedEmpirical_integral, roundingError, sum_div]
      apply sum_congr rfl
      intro j _
      rw [div_mul_eq_mul_div]
      exact congrArg (fun v : ℝ => v / r i) (weightedRoundingTest_mul ⟨w i j, hw i j⟩)
    change Tendsto (fun i => ∫ z, weightedRoundingTest z ∂(ζ (ψ i) : Measure WeightUnit)) atTop
      (𝓝 (∫ z, weightedRoundingTest z ∂(Q : Measure WeightUnit))) at hTest
    simpa only [hEq, hlim] using hTest

end Bounded45
