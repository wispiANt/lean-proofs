module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The no-further-hit product in the hypergeometric Poisson limit of §6. -/

namespace Bounded45

open Filter Finset
open scoped Topology BigOperators

/-- The exponential limit for small decrements and a varying number of factors. -/
theorem one_sub_pow_tendsto_exp {ι : Type*} {l : Filter ι}
    {k : ι → ℕ} {x : ι → ℝ} {b : ℝ} (hx : Tendsto x l (𝓝 0))
    (hmean : Tendsto (fun i => (k i : ℝ) * x i) l (𝓝 b)) :
    Tendsto (fun i => (1 - x i) ^ k i) l (𝓝 (Real.exp (-b))) := by
  have hpos := hx.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hbase : Tendsto (fun i => 1 - x i) l (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx
  have hlo : Tendsto (fun i => -((k i : ℝ) * x i) / (1 - x i)) l (𝓝 (-b)) := by
    simpa only [div_one, Pi.div_def] using hmean.neg.div hbase (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog : Tendsto (fun i => (k i : ℝ) * Real.log (1 - x i)) l (𝓝 (-b)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmean.neg
    · filter_upwards [hpos] with i hi
      have hp := sub_pos.mpr hi
      have h := Real.one_sub_inv_le_log_of_pos hp
      have he : -((k i : ℝ) * x i) / (1 - x i) = k i * (1 - (1 - x i)⁻¹) := by
        field_simp
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    · filter_upwards [hpos] with i hi
      have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hi)
      calc
        _ ≤ (k i : ℝ) * ((1 - x i) - 1) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = -((k i : ℝ) * x i) := by ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr'
  filter_upwards [hpos] with i hi
  rw [Function.comp_apply, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hi)]

/-- Sandwich a product of no-hit probabilities between the powers obtained
by using the largest and smallest possible decrement at every draw. -/
theorem noHitProduct_tendsto_exp {ι : Type*} {l : Filter ι}
    {k : ι → ℕ} {a b : ι → ℝ} {z : ι → ℕ → ℝ} {μ : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (haMean : Tendsto (fun i => (k i : ℝ) * a i) l (𝓝 μ))
    (hbMean : Tendsto (fun i => (k i : ℝ) * b i) l (𝓝 μ))
    (hz : ∀ᶠ i in l, ∀ j < k i, a i ≤ z i j ∧ z i j ≤ b i) :
    Tendsto (fun i => ∏ j ∈ range (k i), (1 - z i j)) l (𝓝 (Real.exp (-μ))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (one_sub_pow_tendsto_exp hb hbMean) (one_sub_pow_tendsto_exp ha haMean)
  · filter_upwards [hz, hb.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with i hi hbi
    have he (x : ℝ) : (∏ _j ∈ range (k i), x) = x ^ k i := by simp
    rw [← he]
    refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hbi) (fun j hj => ?_)
    exact sub_le_sub_left (hi j (mem_range.mp hj)).2 1
  · filter_upwards [hz, hb.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with i hi hbi
    have he (x : ℝ) : (∏ _j ∈ range (k i), x) = x ^ k i := by simp
    rw [← he]
    refine Finset.prod_le_prod₀ (fun j hj => sub_nonneg.mpr ((hi j (mem_range.mp hj)).2.trans hbi))
      (fun j hj => sub_le_sub_left (hi j (mem_range.mp hj)).1 1)

/-- For an exact hit count `j`, the remaining draws avoid the remaining
marked labels. This is the limiting contribution of that product. -/
theorem hypergeomAvoidance_tendsto {ι : Type*} {l : Filter ι}
    {d m n : ι → ℕ} {μ : ℝ} (j : ℕ)
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hm : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 0))
    (hmean : Tendsto (fun i => (d i : ℝ) * m i / n i) l (𝓝 μ))
    (hj : ∀ᶠ i in l, j ≤ d i ∧ j ≤ m i) :
    Tendsto (fun i => ∏ h ∈ range (d i - j),
      (1 - ((m i : ℝ) - j) / ((n i : ℝ) - j - h))) l (𝓝 (Real.exp (-μ))) := by
  have hnInv := tendsto_inv_atTop_zero.comp hn
  have hP : Tendsto (fun i => 1 - (d i : ℝ) / n i) l (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  have hna : ∀ᶠ i in l, 0 < (n i : ℝ) :=
    tendsto_atTop.1 hn 1 |>.mono fun _ hi => zero_lt_one.trans_le hi
  have hpa : ∀ᶠ i in l, 0 < (n i : ℝ) - d i := by
    filter_upwards [hna, hd.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with i hi hdi
    exact sub_pos.mpr ((div_lt_one hi).1 hdi)
  have ha : Tendsto (fun i => ((m i : ℝ) - j) / n i) l (𝓝 0) := by
    have h := hm.sub (hnInv.const_mul (j : ℝ))
    simpa only [mul_zero, sub_zero, sub_div, div_eq_mul_inv, sub_mul, Function.comp_apply] using h
  have haMean : Tendsto (fun i => ((d i - j : ℕ) : ℝ) * (((m i : ℝ) - j) / n i))
      l (𝓝 μ) := by
    have h := ((hmean.sub (hd.const_mul (j : ℝ))).sub (hm.const_mul (j : ℝ))).add
      (hnInv.const_mul ((j : ℝ) ^ 2))
    simp only [mul_zero, sub_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hj] with i hi
    rw [Nat.cast_sub hi.1]
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  have hb : Tendsto (fun i => ((m i : ℝ) - j) / ((n i : ℝ) - d i)) l (𝓝 0) := by
    have h := ha.div hP (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hna, hpa] with i hi hpi
    have hPne : 1 - (d i : ℝ) / n i ≠ 0 :=
      (sub_pos.mpr ((div_lt_one hi).2 (sub_pos.mp hpi))).ne'
    simp only [Pi.div_apply]
    field_simp [hi.ne', hpi.ne', hPne]
  have hbMean : Tendsto (fun i => ((d i - j : ℕ) : ℝ) *
      (((m i : ℝ) - j) / ((n i : ℝ) - d i))) l (𝓝 μ) := by
    have h := haMean.div hP (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hna, hpa] with i hi hpi
    have hPne : 1 - (d i : ℝ) / n i ≠ 0 :=
      (sub_pos.mpr ((div_lt_one hi).2 (sub_pos.mp hpi))).ne'
    simp only [Pi.div_apply]
    field_simp [hi.ne', hpi.ne', hPne]
  refine noHitProduct_tendsto_exp ha hb haMean hbMean ?_
  filter_upwards [hj, hpa] with i hji hpi h hh
  have hhd : (h : ℝ) + j ≤ d i := by
    exact_mod_cast (show h + j ≤ d i by omega)
  have hmj : 0 ≤ (m i : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hji.2)
  have hnj : 0 < (n i : ℝ) - j - h := by linarith
  exact ⟨div_le_div_of_nonneg_left hmj hnj (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]),
    div_le_div_of_nonneg_left hmj hpi (by linarith)⟩

end Bounded45
