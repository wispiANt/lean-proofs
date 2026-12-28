module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! Passing exponential moments to a weak limit under a uniform
second-moment bound for the exponential observable. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

namespace Diffuse

theorem weak_limit_integral_of_square_bound (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (hPQ : Tendsto P atTop (𝓝 Q)) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hif : ∀ i, Integrable f (P i : Measure ℝ))
    (hif₂ : ∀ i, Integrable (fun x => f x^2) (P i : Measure ℝ))
    (B m : ℝ) (hB : 0 ≤ B) (hb : ∀ i, (∫ x, f x^2 ∂(P i : Measure ℝ)) ≤ B)
    (hm : Tendsto (fun i => ∫ x, f x ∂(P i : Measure ℝ)) atTop (𝓝 m)) :
    Integrable f (Q : Measure ℝ) ∧ (∫ x, f x ∂(Q : Measure ℝ)) = m := by
  let g (n : ℕ) (x : ℝ) := min (f x) (n+1)
  have hgn (n : ℕ) (x : ℝ) : 0 ≤ g n x := le_min (hn x) (by positivity)
  have hg (n : ℕ) : Continuous (g n) := hf.min continuous_const
  let G (n : ℕ) : ℝ →ᵇ ℝ :=
    ⟨⟨g n,hg n⟩,2*(n+1),fun x y => by
      rw [Real.dist_eq,abs_le]
      have hU (z : ℝ) : g n z ≤ (n:ℝ)+1 := min_le_right _ _
      constructor <;> linarith only [hgn n x,hgn n y,hU x,hU y]⟩
  have hig (n : ℕ) (P' : ProbabilityMeasure ℝ) : Integrable (g n) (P' : Measure ℝ) := by
    letI : IsProbabilityMeasure (P' : Measure ℝ) := P'.prop
    apply (integrable_const (μ := (P' : Measure ℝ)) ((n:ℝ)+1)).mono' (hg n).aestronglyMeasurable
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (hgn n x)]; exact min_le_right _ _)
  have hconv (n : ℕ) : Tendsto (fun i => ∫ x, g n x ∂(P i : Measure ℝ)) atTop
      (𝓝 (∫ x, g n x ∂(Q : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPQ (G n)
  have hUp (n : ℕ) : (∫ x, g n x ∂(Q : Measure ℝ)) ≤ m :=
    le_of_tendsto_of_tendsto' (hconv n) hm fun i => integral_mono (hig n (P i)) (hif i)
      (fun x => min_le_left _ _)
  have hLo (n : ℕ) : m-B/((n:ℝ)+1) ≤ ∫ x, g n x ∂(Q : Measure ℝ) := by
    refine le_of_tendsto_of_tendsto' (hm.sub_const _) (hconv n) fun i => ?_
    have hp (x : ℝ) : f x-g n x ≤ f x^2/((n:ℝ)+1) := by
      by_cases h : f x ≤ (n:ℝ)+1
      · simp only [g,min_eq_left h,sub_self]
        positivity
      · have hn' : (0:ℝ) < (n:ℝ)+1 := by positivity
        change f x - min (f x) ((n:ℝ)+1) ≤ _
        rw [min_eq_right (not_le.mp h).le,le_div_iff₀ hn']
        nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le (hn x),sq_nonneg ((n:ℝ)+1)]
    have ht := integral_mono ((hif i).sub (hig n (P i))) ((hif₂ i).div_const ((n:ℝ)+1)) hp
    change (∫ x, f x - g n x ∂(P i : Measure ℝ)) ≤ _ at ht
    rw [integral_sub (hif i) (hig n (P i)),integral_div] at ht
    exact sub_le_comm.mp (ht.trans (div_le_div_of_nonneg_right (hb i) (by positivity)))
  have hsup (x : ℝ) : ENNReal.ofReal (f x) = ⨆ n : ℕ, ENNReal.ofReal (g n x) := by
    apply le_antisymm _ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hnx⟩ := exists_nat_ge (f x)
    apply le_trans _ (le_iSup (fun n => ENNReal.ofReal (g n x)) n)
    change _ ≤ ENNReal.ofReal (min (f x) ((n:ℝ)+1))
    rw [min_eq_left (by linarith)]
  have hli : (∫⁻ x, ENNReal.ofReal (f x) ∂(Q : Measure ℝ)) ≤ ENNReal.ofReal m := by
    simp_rw [hsup]
    rw [lintegral_iSup (fun n => (hg n).measurable.ennreal_ofReal)
      (fun n k h x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right h 1)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hig n Q) (ae_of_all _ (hgn n))]
    exact ENNReal.ofReal_le_ofReal (hUp n)
  have hifQ : Integrable f (Q : Measure ℝ) := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (hn _)] using hli.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hifQ,le_antisymm ?_ ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hifQ (ae_of_all _ hn)] at hli
    have hm₀ := (integral_nonneg (hgn 0) : 0 ≤ ∫ x, g 0 x ∂(Q : Measure ℝ)).trans (hUp 0)
    exact (ENNReal.ofReal_le_ofReal_iff hm₀).mp hli
  · have hlim := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) B).comp (tendsto_add_atTop_nat 1)
    have hlim' : Tendsto (fun n : ℕ => m-B/((n:ℝ)+1)) atTop (𝓝 m) := by
      simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,sub_zero] using
        (tendsto_const_nhds (x := m)).sub hlim
    apply le_of_tendsto' hlim'
    intro n
    exact (hLo n).trans (integral_mono (hig n Q) hifQ (fun x => min_le_left _ _))

end Diffuse
