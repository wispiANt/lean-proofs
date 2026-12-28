module

public import BoundProof.Bounded45.EmpiricalWeights
public import BoundProof.Bounded45.FixedOptimum
public import BoundProof.Bounded45.Rounding

@[expose] public section

namespace Bounded45

open Filter Finset MeasureTheory
open scoped Topology BigOperators

private theorem integral_unit_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)}
    {Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hP : Tendsto P l (𝓝 Q))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun i => ∫ x, f x ∂(P i : Measure _)) l (𝓝 (∫ x, f x ∂(Q : Measure _))) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).continuousAt.tendsto.comp hP

set_option maxHeartbeats 1000000 in
/-- A diagonal of near-benchmark fixed-size weighted tails has a subsequence
with vanishing rounding loss and a rounded block at an interior optimizer. -/
theorem fixedEmpiricalLimit {d : ℕ} (hI : InequalityI.{0})
    {c L : ℝ} (hc : 1 ≤ c) (hL : 0 < L) (hd : 1 ≤ d) (hV : 0 < Chord.V d c L)
    {n r t : ℕ → ℕ} (hn₀ : ∀ i, 0 < n i) (hr₀ : ∀ i, 0 < r i)
    (hdn : ∀ i, d ≤ n i) (hn : Tendsto n atTop atTop)
    (hcseq : Tendsto (fun i => (r i : ℝ) * d / n i) atTop (𝓝 c))
    (hLseq : Tendsto (fun i => (t i : ℝ) / r i) atTop (𝓝 L))
    (w : ℕ → ℕ → ℝ) (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1)
    (G : ℕ → Finset (Finset ℕ)) (hG : ∀ i, G i ⊆ (range (n i)).powersetCard d)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hden : ∀ i, (Chord.V d c L - 2 * ε i) * (n i).choose d ≤ ((G i).card : ℝ))
    (htail : ∀ i X, X ∈ G i →
      (∑ x ∈ X, w i x) ≤ ((∑ x ∈ range (n i), w i x) - t i) / r i + ε i) :
    ∃ K : ℕ, K < d ∧ c * (K + L) < d ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun i => (∑ x ∈ range (n (ψ i)), w (ψ i) x) / r (ψ i)) atTop (𝓝 (K + L)) ∧
        Tendsto (fun i => roundingError (w (ψ i)) (range (n (ψ i))) / r (ψ i)) atTop (𝓝 0) := by
  let U := Set.Icc (0 : ℝ) 1
  let f (i : ℕ) (x : Fin (n i)) : U := ⟨w i x.val, hw i x.val⟩
  let P (i : ℕ) : ProbabilityMeasure U := empiricalUnit (hn₀ i) (f i)
  let mean (i : ℕ) := (∑ x ∈ range (n i), w i x) / n i
  let loss (i : ℕ) := roundingError (w i) (range (n i)) / n i
  let total (i : ℕ) := (∑ x ∈ range (n i), w i x) / r i
  let a (i : ℕ) := total i - (t i : ℝ) / r i + ε i
  let col (i : ℕ) := 1 - ((distinctTuples d (n i)).card : ℝ) / (n i : ℝ) ^ d
  obtain ⟨Q, ψ, hψ, hP⟩ := unitLawSubsequence P
  let Qr : ProbabilityMeasure ℝ := Q.map Subtype.val
  have hPr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_subtype_val
  have hrealEq (i : ℕ) : (P i).map Subtype.val =
      empiricalWeights (hn₀ i) (fun x : Fin (n i) => w i x.val) := real_empiricalUnit _ _
  change Tendsto (fun i => (P (ψ i)).map Subtype.val) atTop (𝓝 Qr) at hPr
  simp only [hrealEq] at hPr
  have hQsupp : ∀ᵐ x ∂(Qr : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff continuous_subtype_val.measurable.aemeasurable measurableSet_Icc).2
      (ae_of_all _ Subtype.property)
  let μ := ∫ x, x ∂(Qr : Measure ℝ)
  have hμ : μ = ∫ x : U, (x : ℝ) ∂(Q : Measure U) := by
    exact integral_map continuous_subtype_val.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
  have hmean (i : ℕ) : (∫ x : U, (x : ℝ) ∂(P i : Measure U)) = mean i := by
    rw [integral_empiricalUnit (hn₀ i) (f i) Subtype.val measurable_subtype_coe]
    simp only [mean, f, Fin.sum_univ_eq_sum_range]
  have hmeanlim : Tendsto (fun i => mean (ψ i)) atTop (𝓝 μ) := by
    rw [hμ]
    have hTest := integral_unit_tendsto hP ⟨Subtype.val, continuous_subtype_val⟩
    change Tendsto (fun i => ∫ x : U, (x : ℝ) ∂(P (ψ i) : Measure U)) atTop (𝓝 (∫ x : U, (x : ℝ) ∂(Q : Measure U))) at hTest
    simpa only [hmean] using hTest
  have hxlim : Tendsto (fun i => total (ψ i)) atTop (𝓝 (d * μ / c)) := by
    apply ((hmeanlim.const_mul (d : ℝ)).div (hcseq.comp hψ.tendsto_atTop) (by linarith)).congr
    intro i
    have hni : (n (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hn₀ _).ne'
    have hri : (r (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hr₀ _).ne'
    have hdi : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [mean, total, Pi.div_apply, Function.comp_apply]
    field_simp [hni, hri, hdi]
  have halim : Tendsto (fun i => a (ψ i)) atTop (𝓝 (d * μ / c - L)) := by
    simpa only [a, add_zero, Function.comp_apply] using
      (hxlim.sub (hLseq.comp hψ.tendsto_atTop)).add (hε.comp hψ.tendsto_atTop)
  have hcol : Tendsto (fun i => col (ψ i)) atTop (𝓝 0) := by
    simpa only [col, sub_self, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((distinctFraction_tendsto_one hn d).comp hψ.tendsto_atTop)
  have hvlim : Tendsto (fun i => Chord.V d c L - 2 * ε (ψ i) - col (ψ i)) atTop
      (𝓝 (Chord.V d c L)) := by
    simpa only [mul_zero, sub_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := Chord.V d c L)).sub
        ((hε.comp hψ.tendsto_atTop).const_mul 2)).sub hcol
  have hv (i : ℕ) : Chord.V d c L - 2 * ε i - col i ≤
      (iidSum d (empiricalWeights (hn₀ i) (fun x : Fin (n i) => w i x.val)) : Measure ℝ).real
        (Set.Iic (a i)) := by
    have ht (X) (hX : X ∈ G i) : ∑ x ∈ X, w i x ≤ a i := by
      simpa only [a, total, sub_div] using htail i X hX
    have h := mirroredWeightedTail_le_empirical (hn₀ i) (hdn i) (w i) (a i) (hG i) ht
    have hnPos : (0 : ℝ) < (n i).choose d := by exact_mod_cast Nat.choose_pos (hdn i)
    have hlow := (le_div_iff₀ hnPos).2 (hden i)
    change _ ≤ _ + col i at h
    linarith
  have hv' : ∀ᶠ i in atTop, Chord.V d c L - 2 * ε (ψ i) - col (ψ i) ≤
      ((Measure.pi fun _ : Fin d => (empiricalWeights (hn₀ (ψ i))
        (fun x : Fin (n (ψ i)) => w (ψ i) x.val) : Measure ℝ)) {x | ∑ j, x j ≤ a (ψ i)}).toReal := by
    refine Eventually.of_forall fun i => ?_
    simpa only [Measure.real, measure_iidSum_Iic] using hv (ψ i)
  obtain ⟨hBern, K, hquota, hK, hKOpt⟩ :=
    fixedLimit_extremizer hI d c L hd hc hL hPr hQsupp halim hvlim hV hv'
  have hKd := fixedCandidate_lt hc hL hK
  have hK' : c * (K + L) < d := by
    by_contra! hh
    have hz := fixedCandidate_at_capacity hKd (hK.antisymm hh)
    linarith
  refine ⟨K, hKd, hK', ψ, hψ, ?_, ?_⟩
  · have hμK : (d : ℝ) * μ / c = K + L := by change (d : ℝ) * μ / c - L = K at hquota; linarith
    simpa only [hμK] using hxlim
  · let φ : C(U, ℝ) := ⟨fun x => min (x : ℝ) (1 - x), by fun_prop⟩
    have hφ (i : ℕ) : (∫ x, φ x ∂(P i : Measure U)) = loss i := by
      rw [integral_empiricalUnit (hn₀ i) (f i) φ φ.continuous.measurable]
      have he (x : Fin (n i)) : φ (f i x) = |w i x.val - roundedWeight (w i x.val)| :=
        (weight_rounding_loss (hw i x.val).1 (hw i x.val).2).symm
      simp_rw [he]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun x : ℕ => |w i x - roundedWeight (w i x)|) (n i)
    have hφQ : (∫ x, φ x ∂(Q : Measure U)) = 0 := by
      have hs : ∀ᵐ x : U ∂(Q : Measure U), (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
        apply (ae_map_iff continuous_subtype_val.measurable.aemeasurable ?_).1 hBern
        exact (measurableSet_eq_fun measurable_id measurable_const).union
          (measurableSet_eq_fun measurable_id measurable_const)
      calc
        _ = ∫ _x : U, (0 : ℝ) ∂(Q : Measure U) := by
          apply integral_congr_ae
          filter_upwards [hs] with x hx
          rcases hx with h | h <;> simp [φ, h]
        _ = 0 := integral_zero U ℝ
    have hl : Tendsto (fun i => loss (ψ i)) atTop (𝓝 0) := by
      have hTest := integral_unit_tendsto hP φ
      change Tendsto (fun i => ∫ x : U, φ x ∂(P (ψ i) : Measure U)) atTop
        (𝓝 (∫ x : U, φ x ∂(Q : Measure U))) at hTest
      rw [hφQ] at hTest
      simpa only [hφ] using hTest
    have hnorm := (hl.const_mul (d : ℝ)).div (hcseq.comp hψ.tendsto_atTop)
      (by linarith : c ≠ 0)
    simp only [mul_zero, zero_div] at hnorm
    apply hnorm.congr'
    refine Eventually.of_forall fun i => ?_
    have hni : (n (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hn₀ _).ne'
    have hri : (r (ψ i) : ℝ) ≠ 0 := by exact_mod_cast (hr₀ _).ne'
    have hdi : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [loss, Pi.div_apply, Function.comp_apply]
    field_simp [hni, hri, hdi]

end Bounded45
