module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Find
public import Joined.Window.Statements

@[expose] public section

open Filter
open scoped Topology

namespace Window

theorem exists_slow_diagonal (x : ℕ → ℕ → ℝ)
    (hx : ∀ q, Tendsto (x q) atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun i => x (q i) i) atTop (𝓝 0) := by
  classical
  have hthreshold (q : ℕ) : ∃ N : ℕ, ∀ i ≥ N, |x q i| < 1 / ((q : ℝ) + 1) := by
    have he := Metric.tendsto_nhds.mp (hx q) (1 / ((q : ℝ) + 1)) (by positivity)
    exact eventually_atTop.mp (by simpa [Real.dist_eq] using he)
  choose N hN using hthreshold
  let q (i : ℕ) := Nat.findGreatest (fun k => N k ≤ i) i
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨max k (N k), ?_⟩
    intro i hi
    exact Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
  have hsmall : ∀ᶠ i in atTop, |x (q i) i| ≤ 1 / ((q i : ℝ) + 1) := by
    refine eventually_atTop.mpr ⟨N 0, fun i hi => ?_⟩
    have hs : N (q i) ≤ i :=
      Nat.findGreatest_spec (P := fun k => N k ≤ i) (Nat.zero_le i) hi
    exact (hN (q i) i hs).le
  refine ⟨q, hq, (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_⟩
  exact tendsto_const_nhds.squeeze' (tendsto_one_div_add_atTop_nhds_zero_nat.comp hq)
    (Eventually.of_forall fun i => abs_nonneg (x (q i) i)) hsmall

theorem finite_window_iff : Stmt_W ↔
    ∀ s : Sequence, s.Base → s.EventuallyBlock := by
  constructor
  · rintro ⟨R, η, hη, hw⟩ s hs
    have hr := tendsto_atTop.mp hs.2.1 R
    have hθ := hs.2.2.eventually (gt_mem_nhds hη)
    filter_upwards [hr, hθ] with i hri hθi
    obtain ⟨hv, hrt, hu, hn, hS, hA, hDom⟩ := hs.1 i
    exact hw _ _ hv hri hrt hu hn (le_of_lt hθi) hS hA hDom
  · intro hs
    unfold Stmt_W
    by_contra! hn
    have hbad (i : ℕ) : ∃ (a : Parameters) (D : Family a.n),
        a.Valid ∧ i + 3 ≤ a.r ∧ a.r ≤ 100 * a.t ∧ 0 ≤ a.u ∧
        2 * a.d + a.r - 3 < a.N₀ ∧ a.θ ≤ 1 / ((i : ℝ) + 1) ∧
        Shifted D ∧ Admissible a D ∧ DominatesBlocks a D ∧ ¬ IsBlock a D :=
      hn (i + 3) (1 / ((i : ℝ) + 1)) (by positivity)
    choose a D hvalid hr ht hu hrange hbound hshift hadm hdom hnon using hbad
    let s : Sequence := ⟨a, D⟩
    have hb : s.Base := by
      refine ⟨fun i => ⟨hvalid i, ht i, hu i, hrange i, hshift i, hadm i, hdom i⟩, ?_, ?_⟩
      · exact tendsto_atTop_mono (fun i => (Nat.le_add_right i 3).trans (hr i)) tendsto_id
      · refine tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat ?_ hbound
        intro i
        have hui : (0 : ℝ) ≤ (a i).u := by exact_mod_cast hu i
        unfold s Parameters.θ
        exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hui) (Nat.cast_nonneg _)
    obtain ⟨i, hi⟩ := (hs s hb).exists
    exact hnon i hi

end Window
