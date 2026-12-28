module

public import BoundProof.Bounded45.Setup
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Sequence parameters and their limits at a fixed rank in Proposition 6.1. -/

namespace Bounded45

open Filter
open scoped Topology

noncomputable def FamilySequence.populationRatio (s : FamilySequence) (i : ℕ) : ℝ :=
  (s.r i : ℝ) * s.d i / s.n i

def FamilySequence.blockSize (s : FamilySequence) (K i : ℕ) : ℕ :=
  s.t i + s.r i * K

/-- The ratio (rd/n) stays in a compact interval before either deficit limit. -/
theorem populationRatio_mem {s : FamilySequence} {θ T : ℝ}
    (hr : Tendsto s.r atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) :
    ∀ᶠ i in atTop, s.populationRatio i ∈ Set.Icc (1 : ℝ) T := by
  filter_upwards [tendsto_atTop.1 hr 4, hdata] with i hri hi
  rcases hi with ⟨ht, hn, hk, hlarge, _, hT, -⟩
  have htn : s.t i < s.n i := by omega
  have hnR : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
  have hN : 0 < (s.n i : ℝ) - s.t i := sub_pos.mpr (by exact_mod_cast htn)
  refine ⟨(one_le_div hnR).mpr (by exact_mod_cast hn), ?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) hN (by linarith)).trans hT

theorem blockSize_div_r {s : FamilySequence} {L : ℝ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L)) (K : ℕ) :
    Tendsto (fun i => (s.blockSize K i : ℝ) / s.r i) atTop (𝓝 (L + K)) := by
  apply (hlambda.add_const (K : ℝ)).congr'
  filter_upwards [tendsto_atTop.1 hr 1] with i hi
  have hri : (s.r i : ℝ) ≠ 0 := by exact_mod_cast (show s.r i ≠ 0 by omega)
  simp only [FamilySequence.blockSize, FamilySequence.lambdaRatio, Nat.cast_add, Nat.cast_mul]
  field_simp

/-- Convert the normalised size of a fixed block and normalised exterior deficit
into the exterior expansion used by the recovery theorem. -/
theorem exteriorExpansion_tendsto {s : FamilySequence} {K : ℕ} {p q c : ℝ}
    (hp : p < 1)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hm : Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 p))
    (hq : Tendsto (fun i => (K : ℝ) / s.d i) atTop (𝓝 q))
    (hpos : ∀ᶠ i in atTop, 0 < s.n i ∧ 0 < s.d i) :
    Tendsto (fun i =>
      (s.r i : ℝ) * ((s.d i : ℝ) - K) / ((s.n i : ℝ) - (s.blockSize K i : ℝ)))
      atTop (𝓝 (c * (1 - q) / (1 - p))) := by
  have h := (hc.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hq)).div (tendsto_const_nhds.sub hm)
    (sub_ne_zero.mpr hp.ne')
  apply h.congr'
  filter_upwards [hpos, hm.eventually_lt_const hp] with i hi hmi
  have hn : (0 : ℝ) < s.n i := by exact_mod_cast hi.1
  have hd : (0 : ℝ) < s.d i := by exact_mod_cast hi.2
  have hN : (s.n i : ℝ) - (s.blockSize K i : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hn).1 hmi)).ne'
  have hP : 1 - (s.blockSize K i : ℝ) / s.n i ≠ 0 := sub_ne_zero.mpr hmi.ne'
  simp only [FamilySequence.populationRatio]
  simp only [Pi.div_apply]
  field_simp

theorem blockFraction_tendsto {s : FamilySequence} {K : ℕ} {c L q : ℝ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hq : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 q))
    (hd : ∀ᶠ i in atTop, 0 < s.d i) :
    Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 ((L + K) * c * q)) := by
  apply (((blockSize_div_r hr hlambda K).mul hc).mul hq).congr'
  filter_upwards [tendsto_atTop.1 hr 1, hd] with i hri hdi
  have hr' : (s.r i : ℝ) ≠ 0 := by exact_mod_cast (show s.r i ≠ 0 by omega)
  have hd' : (s.d i : ℝ) ≠ 0 := by exact_mod_cast hdi.ne'
  simp only [FamilySequence.populationRatio]
  by_cases hn : (s.n i : ℝ) = 0
  · simp [hn]
  · field_simp

/-- The range condition forces the ground set to grow with the arity. -/
theorem population_tendsto {s : FamilySequence} {θ T : ℝ}
    (hr : Tendsto s.r atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) :
    Tendsto s.n atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [tendsto_atTop.1 hr (max 4 (100 * N)), hdata] with i hri hi
  have h4 := (le_max_left _ _).trans hri
  have hrN := (le_max_right _ _).trans hri
  have ht := hi.1
  have hk := hi.2.2.1
  have hlarge := hi.2.2.2.1
  omega

/-- In the diverging-deficit regime, the marked and sampled fractions tend
to zero and the mean at each fixed rank tends to its Poisson parameter. -/
theorem divergingRankParameters {s : FamilySequence} {θ T c L : ℝ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : Tendsto s.d atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) (K : ℕ) :
    Tendsto (s.blockSize K) atTop atTop ∧
    Tendsto (fun i => (s.d i : ℝ) / s.n i) atTop (𝓝 0) ∧
    Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 0) ∧
    Tendsto (fun i => (s.d i : ℝ) * s.blockSize K i / s.n i) atTop (𝓝 (c * (L + K))) := by
  have hrR : Tendsto (fun i => (s.r i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hdR : Tendsto (fun i => (s.d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have h1d : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hdR
  have hdp : ∀ᶠ i in atTop, 0 < s.d i := tendsto_atTop.1 hd 1
  have hb := blockSize_div_r hr hlambda K
  have hsample : Tendsto (fun i => (s.d i : ℝ) / s.n i) atTop (𝓝 0) := by
    have h := hc.mul (tendsto_inv_atTop_zero.comp hrR)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [tendsto_atTop.1 hr 1] with i hi
    have he : (s.r i : ℝ) ≠ 0 := by exact_mod_cast (show s.r i ≠ 0 by omega)
    simp only [FamilySequence.populationRatio, Function.comp_apply]
    rw [mul_div_assoc, mul_comm (s.r i : ℝ), mul_assoc, mul_inv_cancel₀ he, mul_one]
  refine ⟨?_, hsample, ?_, ?_⟩
  · refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_atTop.1 hr (100 * B), hdata] with i hri hi
    have ht := hi.1
    unfold FamilySequence.blockSize
    omega
  · simpa only [mul_zero] using blockFraction_tendsto hr hlambda hc h1d hdp
  · apply (hc.mul hb).congr'
    filter_upwards [tendsto_atTop.1 hr 1] with i hi
    have he : (s.r i : ℝ) ≠ 0 := by exact_mod_cast (show s.r i ≠ 0 by omega)
    simp only [FamilySequence.populationRatio]
    by_cases hn : (s.n i : ℝ) = 0
    · simp [hn]
    · field_simp

/-- When the deficit is fixed, the theorem's strict range condition leaves
positive capacity at the zero-quota benchmark. -/
theorem fixedCapacity {s : FamilySequence} {θ T c L : ℝ} {d : ℕ}
    (hc₁ : 1 ≤ c) (hr : Tendsto s.r atTop atTop)
    (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) :
    c * L ≤ (d : ℝ) - 1 := by
  have hc₀ : 0 < c := by linarith
  have hn := population_tendsto hr hdata
  have hnRatio : Tendsto (fun i => (s.n i : ℝ) / s.r i) atTop (𝓝 ((d : ℝ) / c)) := by
    apply (tendsto_const_nhds.div hc hc₀.ne').congr'
    filter_upwards [hd, tendsto_atTop.1 hn 1, tendsto_atTop.1 hr 1, hdata] with i hdi hni hri hi
    have hn₀ : (s.n i : ℝ) ≠ 0 := by exact_mod_cast (show s.n i ≠ 0 by omega)
    have hr₀ : (s.r i : ℝ) ≠ 0 := by exact_mod_cast (show s.r i ≠ 0 by omega)
    have hd₀ : (d : ℝ) ≠ 0 := by
      have h := hi.2.1
      rw [hdi] at h
      exact_mod_cast (show d ≠ 0 by rintro rfl; simp at h; omega)
    simp only [FamilySequence.populationRatio, hdi, Pi.div_apply]
    field_simp [hr₀, hn₀, hd₀]
  have hrR : Tendsto (fun i => (s.r i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hinv := tendsto_inv_atTop_zero.comp hrR
  have hleft : Tendsto (fun i => s.lambdaRatio i + 1 - (3 : ℝ) / s.r i) atTop (𝓝 (L + 1)) := by
    simpa only [mul_zero, sub_zero, div_eq_mul_inv, Function.comp_apply] using
      (hlambda.add_const 1).sub (hinv.const_mul 3)
  have hineq : ∀ᶠ i in atTop, s.lambdaRatio i + 1 - (3 : ℝ) / s.r i ≤ (s.n i : ℝ) / s.r i := by
    filter_upwards [tendsto_atTop.1 hr 4, hdata] with i hri hi
    have ht := hi.2.2.2.1
    have hk := hi.2.2.1
    have hir : (0 : ℝ) < s.r i := by exact_mod_cast (show 0 < s.r i by omega)
    have hlt : (s.t i : ℝ) + s.r i - 3 ≤ s.n i := by
      have h : s.t i + s.r i ≤ s.n i + 3 := by omega
      have hR : (s.t i : ℝ) + s.r i ≤ s.n i + 3 := by exact_mod_cast h
      linarith
    simp only [FamilySequence.lambdaRatio]
    rw [← div_self hir.ne', ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hlt hir.le
  have hlim := le_of_tendsto_of_tendsto hleft hnRatio hineq
  have hmul := (le_div_iff₀ hc₀).1 hlim
  nlinarith


end Bounded45
