module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Joined.BridgeEndpointUnion

@[expose] public section

/-! Combining endpoint moments with the spacing union bound (§3.2). -/

open Finset MeasureTheory
open scoped ENNReal

namespace Diffuse

theorem bridge_endpoint_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y)
    (s A x : ℝ) (hs : 0 < s)
    (hmgf : (∫⁻ ω, ENNReal.ofReal (Real.exp (s*Y ω)) ∂μ) ≤ ENNReal.ofReal (Real.exp A)) :
    μ {ω | (x+A)/s < Y ω} ≤ ENNReal.ofReal (Real.exp (-x)) := by
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (s*Y ω))
  let c := ENNReal.ofReal (Real.exp (x+A))
  have hc₀ : c ≠ 0 := by dsimp [c]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hset : {ω | (x+A)/s < Y ω} ⊆ {ω | c ≤ f ω} := by
    intro ω hω
    change (x+A)/s < Y ω at hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by simpa only [mul_comm] using ((div_lt_iff₀ hs).mp hω).le))
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) (show Measurable f by fun_prop) c
  have h := (mul_le_mul_right (measure_mono hset) c).trans (hmarkov.trans hmgf)
  apply (ENNReal.mul_le_mul_iff_left hc₀ hcTop).mp
  rw [mul_comm _ c, mul_comm _ c]
  refine h.trans_eq ?_
  dsimp [c]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 1
  ring

/-- The boundary error at every spaced endpoint is controlled on a
single event, with failure probability at most 2 exp(-x). -/
theorem bridge_all_endpoint_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M r n : ℕ) (j : ℕ → ℕ) (hr : 0 < r)
    (hleft : ∀ i ≤ n, r*i ≤ j i)
    (hright : ∀ i ≤ n, r*(n-i) ≤ M-j i)
    (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (s a x : ℝ) (hs : 0 < s)
    (hmgf : ∀ i ≤ n,
      let L := Real.log (2 + (min (j i) (M-j i) : ℕ) / (r : ℝ))
      (∫⁻ ω, ENNReal.ofReal (Real.exp (s*Y i ω)) ∂μ) ≤
        ENNReal.ofReal (Real.exp (a*L))) :
    μ {ω | ∃ i ≤ n,
      let L := Real.log (2 + (min (j i) (M-j i) : ℕ) / (r : ℝ))
      (x+(a+2)*L)/s < Y i ω} ≤ ENNReal.ofReal (2*Real.exp (-x)) := by
  let W (i : ℕ) := 2 + (min (j i) (M-j i) : ℕ) / (r : ℝ)
  let L (i : ℕ) := Real.log (W i)
  let bad (i : ℕ) := {ω | (x+(a+2)*L i)/s < Y i ω}
  let rangeI := range (n+1)
  have hset : {ω | ∃ i ≤ n, (x+(a+2)*L i)/s < Y i ω} = ⋃ i ∈ rangeI, bad i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, bad, rangeI, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,h⟩
  have hW (i : ℕ) : 0 < W i := by dsimp [W]; positivity
  have htail (i : ℕ) (hi : i ∈ rangeI) :
      μ (bad i) ≤ ENNReal.ofReal (Real.exp (-x) * (1/W i^2)) := by
    have hm := bridge_endpoint_markov μ (Y i) (hY i) s (a*L i) (x+2*L i) hs
      (hmgf i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    have he : x + 2*L i + a*L i = x + (a+2)*L i := by ring
    rw [he] at hm
    have he' : Real.exp (-(x+2*L i)) = Real.exp (-x) * (1/W i^2) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (2*L i), two_mul, Real.exp_add]
      have hL : Real.exp (L i) = W i := Real.exp_log (hW i)
      rw [hL]
      ring
    rw [he'] at hm
    exact hm
  change μ {ω | ∃ i ≤ n, (x+(a+2)*L i)/s < Y i ω} ≤ _
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum htail).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have h := bridge_endpoint_weights M r n j hr hleft hright
  change (∑ i ∈ rangeI, (1 : ℝ) / W i^2) ≤ 2 at h
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-x))]

end Diffuse
