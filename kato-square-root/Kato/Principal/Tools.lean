/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified to specialize the indicator sum to L² and inline its finite sum argument. -/
module

/- weights over `ℤⁿ`, cube geometry, `L²` tools. informal-proof.md section 5.
`hasSum_toLp_indicator` is adapted from
`TauCeti/MeasureTheory/Function/Lp/InfiniteSum.lean` (Tau Ceti, Apache-2.0). -/
public import Kato.Space
public import Mathlib.Analysis.PSeries
public import TauCeti.Analysis.MeanInequalities
public import TauCeti.MeasureTheory.Integral.Bochner.Holder
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

@[expose] public section

open MeasureTheory TauCeti Filter
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

namespace Kato

variable {n : ℕ}

/-! ### Weights -/

/-- `(1 + |p|)ʳ` as an extended nonnegative real. -/
def wt (r : ℕ) (p : Fin n → ℤ) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖p‖) ^ r)

theorem one_le_wtr (p : Fin n → ℤ) : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]

theorem wt_ne_zero (r : ℕ) (p : Fin n → ℤ) : wt r p ≠ 0 := by
  have := one_le_wtr p
  simp only [wt, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem wt_ne_top (r : ℕ) (p : Fin n → ℤ) : wt r p ≠ ∞ := ENNReal.ofReal_ne_top

theorem wt_add (r s : ℕ) (p : Fin n → ℤ) : wt (r + s) p = wt r p * wt s p := by
  have := one_le_wtr p
  rw [wt, wt, wt, ← ENNReal.ofReal_mul (by positivity), pow_add]

theorem wt_mul_inv (r s : ℕ) (p : Fin n → ℤ) : wt r p * (wt (r + s) p)⁻¹ = (wt s p)⁻¹ := by
  rw [wt_add, ENNReal.mul_inv (.inl (wt_ne_zero _ _)) (.inl (wt_ne_top _ _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (wt_ne_zero _ _) (wt_ne_top _ _), one_mul]

/-- One-dimensional weight. -/
def f1 (a : ℤ) : ℝ≥0∞ := ENNReal.ofReal (((1 + |(a : ℝ)|) ^ 2)⁻¹)

theorem tsum_f1 : ∑' a, f1 a ≠ ∞ := by
  have h : Summable fun a : ℤ => ((1 + |(a : ℝ)|) ^ 2)⁻¹ := by
    have h2 : Summable fun a : ℤ => 1 / |(a : ℝ)| ^ (2 : ℝ) :=
      (Real.summable_abs_int_rpow one_lt_two).congr fun a => by
        rw [Real.rpow_neg (abs_nonneg _), one_div]
    refine Summable.of_norm_bounded_eventually h2 ?_
    refine (Set.finite_singleton (0 : ℤ)).subset fun a ha => ?_
    by_contra h0
    refine ha ?_
    change ‖((1 + |(a : ℝ)|) ^ 2)⁻¹‖ ≤ 1 / |(a : ℝ)| ^ (2 : ℝ)
    have h0' : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, one_div]
    gcongr
    linarith
  exact h.tsum_ofReal_ne_top

theorem tsum_prod_f1 (n : ℕ) : ∑' p : Fin n → ℤ, ∏ i, f1 (p i) = (∑' a, f1 a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
    rw [pow_succ']

/-- The total weight. -/
def S0 (n : ℕ) : ℝ≥0∞ := ∑' p : Fin n → ℤ, (wt (2 * n) p)⁻¹

theorem S0_ne_top (n : ℕ) : S0 n ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.pow_ne_top tsum_f1 (n := n)) ?_
  rw [← tsum_prod_f1]
  refine tsum_le_tsum fun p => ?_
  have h1 := one_le_wtr p
  simp only [f1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, wt,
    ← ENNReal.ofReal_inv_of_pos (by positivity), Finset.prod_inv_distrib, Finset.prod_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ∏ i, (1 + |(p i : ℝ)|) ≤ (1 + ‖p‖) ^ n := by
    calc ∏ i, (1 + |(p i : ℝ)|) ≤ ∏ _i : Fin n, (1 + ‖p‖) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          have := norm_le_pi_norm p i
          rw [Int.norm_eq_abs] at this
          linarith
      _ = _ := by simp
  rw [mul_comm 2 n, pow_mul]
  gcongr

/-- Exponential decay beats the weights. -/
theorem exp_le_wt {c : ℝ} (hc : 0 < c) (M : ℕ) : ∃ K : ℝ≥0, ∀ p : Fin n → ℤ,
    ENNReal.ofReal (Real.exp (-(c * (‖p‖ - 1)))) ≤ K * (wt M p)⁻¹ := by
  refine ⟨(M.factorial / c ^ M * Real.exp (2 * c)).toNNReal, fun p => ?_⟩
  have h1 := one_le_wtr p
  have h := Real.pow_div_factorial_le_exp (x := c * (1 + ‖p‖)) (by positivity) M
  rw [wt, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  change _ ≤ ENNReal.ofReal _ * _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -(c * (‖p‖ - 1)) = 2 * c - c * (1 + ‖p‖) by ring, Real.exp_sub, div_eq_mul_inv,
    mul_right_comm, mul_comm (Real.exp (2 * c))]
  gcongr
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Cubes -/

theorem mem_cube {k : ℤ} {m : Fin n → ℤ} {x : E n} : x ∈ cube k m ↔ dyadicIndex k x.ofLp = m :=
  mem_dyadicCube

theorem mem_cube_iff {k : ℤ} {m : Fin n → ℤ} {x : E n} :
    x ∈ cube k m ↔ ∀ i, (m i : ℝ) * 2 ^ k ≤ x i ∧ x i < (m i + 1) * 2 ^ k := by
  have : x ∈ cube k m ↔ x.ofLp ∈ dyadicCube k m := Iff.rfl
  rw [this, dyadicCube_eq_pi]; simp [Set.mem_pi]

theorem pairwise_disjoint_cube (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun m : Fin n → ℤ => cube k m) := fun _ _ h =>
  Set.disjoint_left.2 fun _ hx hy => h ((mem_cube.mp hx).symm.trans (mem_cube.mp hy))

theorem iUnion_cube (k : ℤ) (q : Fin n → ℤ) : ⋃ p : Fin n → ℤ, cube k (q + p) = Set.univ :=
  Set.iUnion_eq_univ_iff.2 fun x => ⟨dyadicIndex k x.ofLp - q, by rw [mem_cube]; abel⟩

theorem lintegral_cubes (k : ℤ) (f : E n → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' m : Fin n → ℤ, ∫⁻ x in cube k m, f x := by
  rw [← lintegral_iUnion (measurableSet_cube k) (pairwise_disjoint_cube k)]
  have := iUnion_cube k (0 : Fin n → ℤ)
  simp only [zero_add] at this
  rw [this, Measure.restrict_univ]

theorem volume_cube_ne_top (k : ℤ) (m : Fin n → ℤ) : volume (cube k m) ≠ ∞ := by
  rw [volume_cube]; exact ENNReal.ofReal_ne_top

theorem volume_cube_ne_zero (k : ℤ) (m : Fin n → ℤ) : volume (cube k m) ≠ 0 := by
  rw [volume_cube]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

theorem dist_cube_le (k : ℤ) (m p : Fin n → ℤ) {x y : E n} (hx : x ∈ cube k m)
    (hy : y ∈ cube k (m + p)) : 2 ^ k * (‖p‖ - 1) ≤ dist x y := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [mem_cube_iff] at hx hy
  have key : ‖p‖ ≤ dist x y / 2 ^ k + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h3 := PiLp.norm_apply_le (x - y) i
    rw [← dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h3
    obtain ⟨a1, a2⟩ := hx i
    obtain ⟨b1, b2⟩ := hy i
    simp only [Pi.add_apply, Int.cast_add] at b1 b2
    rw [Int.norm_eq_abs, div_add_one h2.ne', le_div_iff₀ h2, ← abs_of_pos h2, ← abs_mul,
      abs_of_pos h2, abs_le]
    constructor <;> nlinarith
  rw [← sub_le_iff_le_add, le_div_iff₀ h2] at key
  linarith

/-! ### `L²` tools -/

theorem enorm_sq_eq {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    (f : Lp F 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  rw [Lp.eNorm_def]
  simpa using this

/-- Cutting to a countable partition, in `L²`. Adapted from Tau Ceti `hasSum_toLp_indicator`. -/
theorem hasSum_toLp_indicator {α F ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [Countable ι] {f : α → F} (hf : MemLp f 2 μ) {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hcov : ⋃ i, s i = Set.univ) :
    HasSum (fun i => (hf.indicator (hs i).nullMeasurableSet).toLp ((s i).indicator f))
      (hf.toLp f) := by
  have hsum (T : Finset ι) :
      ∑ i ∈ T, (hf.indicator (hs i).nullMeasurableSet).toLp ((s i).indicator f) =
        (hf.indicator (T.measurableSet_biUnion fun i _ => hs i).nullMeasurableSet).toLp
          ((⋃ i ∈ T, s i).indicator f) := by
    refine Lp.ext ((Lp.coeFn_finsetSum _ _).trans ?_)
    filter_upwards [MemLp.coeFn_toLp
        (hf.indicator (T.measurableSet_biUnion fun i _ => hs i).nullMeasurableSet),
      ae_all_iff.2 fun i => MemLp.coeFn_toLp (hf.indicator (hs i).nullMeasurableSet)] with x hx hxi
    rw [hx, Finset.indicator_biUnion_apply T s (hd.set_pairwise _), Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hxi i
  unfold HasSum
  simp only [SummationFilter.unconditional_filter, hsum]
  refine TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le (by simp) _ (MemLp.coeFn_toLp hf)
    (fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) (.of_forall fun x => ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun T hT => ?_)
  exact (Set.indicator_of_mem (Set.mem_biUnion (Finset.singleton_subset_iff.1 hT) hi) f).symm

/-- Off-diagonal bounds between cubes of the scale of the operator. -/
def CubeOff (K : ℝ≥0) (k : ℤ) (T : L2V n →L[ℂ] L2 n) : Prop :=
  ∀ (m p : Fin n → ℤ) (g : L2V n), (∀ᵐ x, x ∉ cube k (m + p) → g x = 0) →
    ∫⁻ x in cube k m, ‖T g x‖ₑ ^ 2 ≤ K * (wt (4 * n + 2) p)⁻¹ * ‖g‖ₑ ^ 2

theorem exists_cubeOff (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ K : ℝ≥0,
    ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∀ k : ℤ, CubeOff K k ((sys n).theta a (2 ^ k)) := by
  obtain ⟨c, hc, C, h⟩ := offdiag (n := n) hlam hle
  obtain ⟨K, hK⟩ := exp_le_wt (n := n) hc (4 * n + 2)
  refine ⟨C * K, fun a ha k m p g hg => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  refine (h a ha _ h2 (cube k m) (cube k (m + p)) (2 ^ k * (‖p‖ - 1)) (measurableSet_cube _ _)
    (measurableSet_cube _ _) (fun x hx y hy => dist_cube_le k m p hx hy) g hg).trans ?_
  rw [show c * (2 ^ k * (‖p‖ - 1)) / 2 ^ k = c * (‖p‖ - 1) by field_simp, ENNReal.coe_mul,
    mul_assoc (C : ℝ≥0∞) K]
  gcongr
  exact hK p

end Kato
