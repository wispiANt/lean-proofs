module

public import Joined.Window.Diagonal
public import Joined.Window.Minimize

@[expose] public section

open Filter
open scoped Topology

namespace Window

/-- The minimization step of §29.2 uses relative closeness at every location
width. It does not need the change-of-width estimate in §21.2. -/
theorem minimizing_location_width {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hDiffuse : s.Diffuse)
    {K₀ : ℕ → ℕ} (hLoc : LocationWidths s K₀) (hK₀ : Tendsto K₀ atTop atTop)
    {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    (hShort : Tendsto (fun i => ShortWidth s δ₀ K₀ i /
      (Split.pure (s.params i) (K₀ i)).P) atTop (𝓝 0))
    (h19 : Stmt_19_1) (h20 : Stmt_20_1) :
    ∃ K : ℕ → ℕ, LocationWidths s K ∧ RelClose s K ∧ MinimalWidth s δ₀ K ∧
      (∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i) ∧
      ∃ q : (i : ℕ) → PrecisionScore (s.params i).n, PrecisionBound s K q := by
  let a := s.params
  let P i := (Split.pure (a i) (K₀ i)).P
  let U := ShortWidth s δ₀ K₀
  have hx (q : ℕ) : Tendsto (fun i => ((q : ℝ) + 1) * (U i / P i)) atTop (𝓝 0) :=
    by simpa using hShort.const_mul ((q : ℝ) + 1)
  obtain ⟨q, hq, hqSmall⟩ := exists_slow_diagonal _ hx
  let R i := q i + 1
  have hRT : Tendsto R atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ _) hq
  obtain ⟨K, hPure, hBounds, hMin⟩ :=
    minimizing_width_exists hs hLoc.1 hδ R (fun i => Nat.succ_pos _) hRT
  let Δ i := |(K i : ℝ) - K₀ i|
  have hRlim : Tendsto (fun i => ((R i : ℝ) * (U i / P i)) * (U i / P i)) atTop (𝓝 0) := by
    have hq' : Tendsto (fun i => (R i : ℝ) * (U i / P i)) atTop (𝓝 0) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using hqSmall
    simpa using hq'.mul hShort
  have hv : Tendsto (fun i => Δ i / (K₀ i : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hRlim
      (Eventually.of_forall fun i => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [hBounds] with i hi
    have hP₂ : (P i)^2 = (K₀ i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    calc
      _ ≤ (R i : ℝ) * (U i)^2 / (K₀ i : ℝ) := div_le_div_of_nonneg_right hi.2 (Nat.cast_nonneg _)
      _ = _ := by rw [← hP₂]; ring
  have hw : Tendsto (fun i => (width (a i) (K i) : ℝ) / width (a i) (K₀ i)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hK₀.eventually_ge_atTop 1, Metric.tendsto_nhds.mp hv ε hε] with i hk hi
    have hkr : (0 : ℝ) < K₀ i := by exact_mod_cast (show 0 < K₀ i from hk)
    have hr : (0 : ℝ) < (a i).r := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hm : (0 : ℝ) < width (a i) (K₀ i) := by
      exact_mod_cast (Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) _)
    have he : (width (a i) (K i) : ℝ) - width (a i) (K₀ i) =
        (a i).r * ((K i : ℝ) - K₀ i) := by simp [width]; ring
    have hrm : ((a i).r : ℝ) * K₀ i ≤ width (a i) (K₀ i) := by
      simp only [width, Nat.cast_add, Nat.cast_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [Real.dist_eq, div_sub_one hm.ne', abs_div, he, abs_mul, abs_of_pos hr, abs_of_pos hm]
    apply lt_of_le_of_lt _ (show Δ i / (K₀ i : ℝ) < ε by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (show 0 ≤ Δ i from abs_nonneg _) hkr.le)] at hi
      exact hi)
    apply (div_le_div_iff₀ hm hkr).mpr
    change ((a i).r : ℝ) * Δ i * K₀ i ≤ Δ i * width (a i) (K₀ i)
    rw [mul_right_comm, mul_comm (((a i).r : ℝ) * K₀ i)]
    exact mul_le_mul_of_nonneg_left hrm (show 0 ≤ Δ i from abs_nonneg _)
  have hn : LocationWidths s K := by
    refine ⟨hPure, ?_⟩
    have h := hw.mul hLoc.2
    rw [one_mul] at h
    refine h.congr fun i => ?_
    have hm : (0 : ℝ) < width (a i) (K₀ i) := by
      exact_mod_cast (Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) _)
    rw [div_mul_div_comm, mul_comm ((width (a i) (K₀ i) : ℕ) : ℝ), mul_div_mul_right _ _ hm.ne']
  exact ⟨K, hn, h19 s hs hCase hDiffuse K hn, hMin, hBounds.mono fun _ hi => hi.1,
    h20 s hs hCase hDiffuse K hn⟩

end Window
