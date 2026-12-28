module

import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The logarithmic derivative `psi` of the real Gamma function on `(0, ∞)`, its derivatives as series
`Sk k x = ∑ 1 / (x + n) ^ k`, and the bounds by powers of `1 / x` that the local calculus needs. -/
open Filter Topology Set
namespace Corner

noncomputable def psi (x : ℝ) : ℝ := deriv (fun y => Real.log (Real.Gamma y)) x
noncomputable def Sk (k : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, 1 / (x + n) ^ k

theorem diff_logGamma {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (fun y => Real.log (Real.Gamma y)) x := by
  refine (Real.differentiableAt_Gamma fun m => ?_).log (Real.Gamma_pos_of_pos hx).ne'
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem hasDerivAt_logGamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (psi x) x := (diff_logGamma hx).hasDerivAt

theorem logGamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  have h1 : HasDerivAt (fun y => Real.log (Real.Gamma (y + 1))) (psi (x + 1)) x := by
    simpa using (hasDerivAt_logGamma (by linarith : 0 < x + 1)).comp_add_const x 1
  have h2 : HasDerivAt (fun y => Real.log (Real.Gamma y) + Real.log y) (psi x + 1 / x) x := by
    simpa using (hasDerivAt_logGamma hx).fun_add (Real.hasDerivAt_log hx.ne')
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hx] with y hy using logGamma_add_one hy

theorem psi_le_log {x : ℝ} (hx : 0 < x) : psi x ≤ Real.log x := by
  have h := Real.convexOn_log_Gamma.deriv_le_slope (x := x) (y := x + 1) (mem_Ioi.2 hx)
    (mem_Ioi.2 (by linarith)) (by linarith) (diff_logGamma hx)
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one, logGamma_add_one hx] at h
  have : deriv (Real.log ∘ Real.Gamma) x = psi x := rfl
  rw [this] at h; linarith

theorem log_le_psi {x : ℝ} (hx : 0 < x) : Real.log x - 1 / x ≤ psi x := by
  have h := Real.convexOn_log_Gamma.slope_le_deriv (x := x) (y := x + 1) (mem_Ioi.2 hx)
    (mem_Ioi.2 (by linarith)) (by linarith) (diff_logGamma (by linarith))
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one, logGamma_add_one hx] at h
  have : deriv (Real.log ∘ Real.Gamma) (x + 1) = psi (x + 1) := rfl
  rw [this, psi_add_one hx] at h; linarith

theorem summable_Sk {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) : Summable fun n : ℕ => 1 / (x + n) ^ k := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < k)))
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)

theorem hasDerivAt_Sk {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) : HasDerivAt (Sk k) (-(k * Sk (k + 1) x)) x := by
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => k * (1 / (x / 2 + n) ^ (k + 1)))
    (g := fun (n : ℕ) (y : ℝ) => 1 / (y + n) ^ k) (g' := fun (n : ℕ) (y : ℝ) => -(k * (1 / (y + n) ^ (k + 1))))
    (t := Ioi (x / 2)) (y₀ := x) (y := x)
    ((summable_Sk (by omega : 2 ≤ k + 1) (by linarith : 0 < x / 2)).mul_left _) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (mem_Ioi.2 (by linarith)) (summable_Sk hk hx) (mem_Ioi.2 (by linarith))
  · rw [tsum_neg, tsum_mul_left] at h; exact h
  · intro n y hy
    have hy : x / 2 < y := hy
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : y + n ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => (y + n) ^ k) (k * (y + n) ^ (k - 1)) y := by
      simpa using ((hasDerivAt_id y).add_const (n : ℝ)).fun_pow k
    have h2 := h1.inv (pow_ne_zero k h0)
    simp only [one_div]
    refine h2.congr_deriv ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  · intro n y hy
    have hy : x / 2 < y := hy
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [norm_neg, Real.norm_of_nonneg (by have : 0 < y + n := by linarith
                                          positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- the digamma series, up to a constant -/
theorem psi_series {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => 1 / (1 + (n:ℝ)) - 1 / (x + n)) (psi x - psi 1) := by
  have key : ∀ y : ℝ, 0 < y → ∀ N : ℕ, psi (y + N) = psi y + ∑ n ∈ Finset.range N, 1 / (y + n) := by
    intro y hy N
    induction N with
    | zero => simp
    | succ N ih =>
      have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← psi_add_one (by linarith)]; push_cast; ring_nf
  have hs : Summable (fun n : ℕ => 1 / (1 + (n:ℝ)) - 1 / (x + n)) := by
    have h2 := (summable_Sk (le_refl 2) (lt_min one_pos hx)).mul_left |x - 1|
    refine Summable.of_norm_bounded h2 fun n => ?_
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hm : 0 < min 1 x := lt_min one_pos hx
    have e : 1 / (1 + (n:ℝ)) - 1 / (x + n) = (x - 1) * (1 / ((1 + n) * (x + n))) := by
      field_simp; ring
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq]
    exact mul_le_mul (by linarith [min_le_left 1 x]) (by linarith [min_le_right 1 x]) (by positivity) (by positivity)
  rw [hs.hasSum_iff_tendsto_nat]
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (1 + (n:ℝ)) - 1 / (x + n))
      = psi x - psi 1 - (psi (x + N) - psi (1 + N)) := by
    intro N; rw [Finset.sum_sub_distrib, key x hx, key 1 one_pos]; ring
  simp_rw [e]
  have h0 : Tendsto (fun N : ℕ => psi (x + N) - psi (1 + N)) atTop (𝓝 0) := by
    have hT : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hx' : Tendsto (fun N : ℕ => x + (N : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ hT
    have h1' : Tendsto (fun N : ℕ => (1:ℝ) + (N : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ hT
    have a1 : Tendsto (fun N : ℕ => 1 / (x + (N:ℝ))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hx'
    have a2 : Tendsto (fun N : ℕ => 1 / (1 + (N:ℝ))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1'
    have a3 : Tendsto (fun N : ℕ => Real.log (x + N) - Real.log (1 + N)) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => (x - 1) * (1 / (1 + (N:ℝ))) + 1) atTop (𝓝 1) := by
        simpa using (a2.const_mul (x - 1)).add_const 1
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp this
      rw [Real.log_one] at this
      refine this.congr fun N => ?_
      have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
      rw [Function.comp, ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => (Real.log (x + N) - Real.log (1 + N)) - 1 / (x + (N:ℝ)))
      (h := fun N : ℕ => (Real.log (x + N) - Real.log (1 + N)) + 1 / (1 + (N:ℝ)))
      (by simpa using a3.sub a1) (by simpa using a3.add a2) ?_ ?_
    · intro N
      have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
      have := log_le_psi (by linarith : 0 < x + N); have := psi_le_log (by linarith : (0:ℝ) < 1 + N)
      simp only; linarith
    · intro N
      have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
      have := psi_le_log (by linarith : 0 < x + N); have := log_le_psi (by linarith : (0:ℝ) < 1 + N)
      simp only; linarith
  simpa using h0.const_sub (psi x - psi 1)

theorem hasDerivAt_psi {x : ℝ} (hx : 0 < x) : HasDerivAt psi (Sk 2 x) x := by
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => 1 / (x / 2 + n) ^ 2)
    (g := fun (n : ℕ) (y : ℝ) => 1 / (1 + (n:ℝ)) - 1 / (y + n)) (g' := fun (n : ℕ) (y : ℝ) => 1 / (y + n) ^ 2)
    (t := Ioi (x / 2)) (y₀ := x) (y := x)
    (summable_Sk (le_refl 2) (by linarith : 0 < x / 2)) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (mem_Ioi.2 (by linarith)) (psi_series hx).summable (mem_Ioi.2 (by linarith))
  · have h' := h.add_const (psi 1)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [(psi_series hy).tsum_eq]; ring
  · intro n y hy
    have hy : x / 2 < y := hy
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : y + n ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id y).add_const (n : ℝ)).inv h0).const_sub (1 / (1 + (n:ℝ)))
    simp only [one_div] at h1 ⊢
    refine h1.congr_deriv ?_
    simp only [id]; field_simp
  · intro n y hy
    have hy : x / 2 < y := hy
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem hasSum_tele {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {x : ℝ}
    (h0 : ∀ n : ℕ, 0 ≤ f (x + n) - f (x + n + 1)) : HasSum (fun n : ℕ => f (x + n) - f (x + n + 1)) (f x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (f (x + n) - f (x + n + 1)) = f x - f (x + N) := by
    intro N
    have := Finset.sum_range_sub' (fun n : ℕ => f (x + n)) N
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at this
    exact this
  simp_rw [e]
  have hT : Tendsto (fun N : ℕ => f (x + (N : ℝ))) atTop (𝓝 0) :=
    hf.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using hT.const_sub (f x)

theorem tendsto_inv_pow_zero {k : ℕ} (hk : k ≠ 0) (c : ℝ) : Tendsto (fun y : ℝ => c / y ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)

theorem Sk_nonneg (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ Sk k x := tsum_nonneg fun n => by positivity

theorem Sk_bounds {k : ℕ} (hk : 2 ≤ k) {c x : ℝ} (hx : 0 < x) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h1 : ∀ y, 0 < y → 0 ≤ f y - f (y + 1) ∧ f y - f (y + 1) ≤ 1 / y ^ k ∧ 1 / (y + 1) ^ k ≤ f y - f (y + 1))
    (hc : f x = c) : c ≤ Sk k x ∧ Sk k x ≤ c + 1 / x ^ k := by
  have hn : ∀ n : ℕ, 0 < x + n := fun n => by positivity
  have hs := hasSum_tele hf (x := x) fun n => (h1 _ (hn n)).1
  constructor
  · rw [← hc, ← hs.tsum_eq]
    exact hs.summable.tsum_le_tsum (fun n => (h1 _ (hn n)).2.1) (summable_Sk hk hx)
  · rw [Sk, (summable_Sk hk hx).tsum_eq_zero_add, ← hc, ← hs.tsum_eq, add_comm]
    simp only [Nat.cast_zero, add_zero]
    refine add_le_add_left (((summable_nat_add_iff 1).2 (summable_Sk hk hx)).tsum_le_tsum (fun n => ?_) hs.summable) _
    have := (h1 _ (hn n)).2.2
    push_cast; rw [← add_assoc]; exact this

theorem S2_bounds {x : ℝ} (hx : 0 < x) : 1 / x ≤ Sk 2 x ∧ Sk 2 x ≤ 1 / x + 1 / x ^ 2 := by
  refine Sk_bounds (le_refl 2) hx (f := fun y => 1 / y ^ 1) (tendsto_inv_pow_zero one_ne_zero 1) (fun y hy => ?_)
    (by simp)
  have e : 1 / y ^ 1 - 1 / (y + 1) ^ 1 = 1 / (y * (y + 1)) := by field_simp; ring
  simp only [e]
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by nlinarith),
    one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩

theorem S3_bounds {x : ℝ} (hx : 0 < x) : 1 / 2 / x ^ 2 ≤ Sk 3 x ∧ Sk 3 x ≤ 1 / 2 / x ^ 2 + 1 / x ^ 3 := by
  refine Sk_bounds (by norm_num) hx (f := fun y => 1 / 2 / y ^ 2) (tendsto_inv_pow_zero two_ne_zero _) (fun y hy => ?_) rfl
  have e : 1 / 2 / y ^ 2 - 1 / 2 / (y + 1) ^ 2 = (y + 1 / 2) / (y ^ 2 * (y + 1) ^ 2) := by field_simp; ring
  simp only [e]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hy 2, pow_pos hy 3, pow_pos hy 4]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hy 2, pow_pos hy 3, pow_pos hy 4]

theorem S4_le {x : ℝ} (hx : 0 < x) : Sk 4 x ≤ 1 / x ^ 2 * (1 / x + 1 / x ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S2_bounds hx).2 (by positivity))
  rw [Sk, Sk, ← tsum_mul_left]
  refine (summable_Sk (by norm_num) hx).tsum_le_tsum (fun n => ?_) ((summable_Sk (le_refl 2) hx).mul_left _)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : x ^ 2 ≤ (x + n) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  nlinarith [sq_nonneg (x + n)]

end Corner
