module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! Compactness of the finite moment image in the separation step of §4.1. -/

open Filter Set
open scoped Topology

namespace Diffuse

/-- A continuous linear map sends bounded closed convex subsets of a real
Hilbert space to closed subsets. We use the minimum-norm points of nested
closed inverse images of shrinking balls. -/
theorem hilbert_closed_convex_image
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (K : Set E) (hK : IsClosed K) (hc : Convex ℝ K)
    (R : ℝ) (hb : ∀ x ∈ K, ‖x‖ ≤ R) :
    IsClosed (T '' K) := by
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let ρ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let B (n : ℕ) : Set E := K ∩ T ⁻¹' Metric.closedBall y (ρ n)
  have hρpos (n : ℕ) : 0 < ρ n := by dsimp [ρ]; positivity
  have hρanti : Antitone ρ := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hρ : Tendsto ρ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hB (n : ℕ) : (B n).Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hy (ρ n) (hρpos n)
    exact ⟨x, hx, Metric.mem_closedBall.2 (by simpa [dist_comm] using h.le)⟩
  have hclosed (n : ℕ) : IsClosed (B n) := hK.inter (Metric.isClosed_closedBall.preimage T.continuous)
  have hconv (n : ℕ) : Convex ℝ (B n) := hc.inter
    ((convex_closedBall y (ρ n)).linear_preimage T.toLinearMap)
  have hnest : Antitone B := fun _ _ hnm => inter_subset_inter_right _ (preimage_mono (Metric.closedBall_subset_closedBall (hρanti hnm)))
  have hmin (n : ℕ) : ∃ z ∈ B n, ∀ w ∈ B n, ‖z‖ ≤ ‖w‖ := by
    obtain ⟨z, hz, h⟩ :=
      exists_norm_eq_iInf_of_complete_convex (hB n) (hclosed n).isComplete (hconv n) (0 : E)
    refine ⟨z, hz, fun w hw => ?_⟩
    simp only [zero_sub, norm_neg] at h
    rw [h]
    have hbdd : BddBelow (range (fun t : B n => ‖(t : E)‖)) :=
      ⟨(0 : ℝ), fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg (t : E)⟩
    exact ciInf_le hbdd ⟨w, hw⟩
  choose z hz hzmin using hmin
  let a (n : ℕ) := ‖z n‖ ^ 2
  have hmono : Monotone a := fun n m hnm =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hzmin n (z m) (hnest hnm (hz m)))
  have hR : 0 ≤ R := (norm_nonneg (z 0)).trans (hb _ (hz 0).1)
  have haB : BddAbove (range a) := ⟨R ^ 2, fun _ ⟨n, hn⟩ =>
    hn ▸ (sq_le_sq₀ (norm_nonneg _) hR).mpr (hb _ (hz n).1)⟩
  have halim := tendsto_atTop_ciSup hmono haB
  have hdist {n m : ℕ} (hnm : n ≤ m) : dist (z n) (z m) ^ 2 ≤ 2 * (a m - a n) := by
    have hm := hconv n (hz n) (hnest hnm (hz m))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rw [← smul_add] at hm
    have hmid := hzmin n _ hm
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hmid
    have hmid2 := (sq_le_sq₀ (norm_nonneg (z n)) (by positivity)).mpr hmid
    have hp := parallelogram_law_with_norm ℝ (z n) (z m)
    rw [dist_eq_norm]
    dsimp [a]
    nlinarith
  have hcauchy : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 halim (ε ^ 2 / 4) he
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hn' := abs_lt.mp (show |a n - (⨆ i, a i)| < ε ^ 2 / 4 by
      simpa [Real.dist_eq] using hN n hn)
    have hm' := abs_lt.mp (show |a m - (⨆ i, a i)| < ε ^ 2 / 4 by
      simpa [Real.dist_eq] using hN m hm)
    have hsq : dist (z n) (z m) ^ 2 < ε ^ 2 := by
      rcases le_total n m with hnm | hmn
      · linarith [hdist hnm, hn'.1, hm'.2]
      · rw [dist_comm]
        linarith [hdist hmn, hm'.1, hn'.2]
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
  obtain ⟨x, hxlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx : x ∈ K := hK.mem_of_tendsto hxlim (.of_forall fun n => (hz n).1)
  have hy' : Tendsto (fun n => T (z n)) atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hz n).2) hρ
  have heq := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hxlim) hy'
  exact ⟨x, hx, heq⟩

end Diffuse
