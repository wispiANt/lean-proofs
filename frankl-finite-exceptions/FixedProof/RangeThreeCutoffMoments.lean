module

public import FixedProof.LocationCutoffProjection
public import FixedProof.OriginalModifiedMoments
public import FixedProof.CutLongWindow
public import FixedProof.CutoffOrderMoments
public import FixedProof.DesignatedCutoffMoments

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1400000 in
/-- The modified cutoff moments in Lemma 62(b), on both the uniform
row law and the actual designated row law, and on the order space
of Proposition 60. The moment constant is independent of δ. -/
theorem range_three_cutoff_moments {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (k : ℕ) :
    ∃ M δ₁ : ℝ, 0 < M ∧ 0 < δ₁ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
      ∃ T γ : ℝ, 0 < γ ∧
      ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
        |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n →
        η ≤ γ → (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
        ∀ δ : ℝ, 0 ≤ δ → 4 * ((r : ℝ) - 1) * δ ≤ 1 →
        let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
        let c := normalizedScore m (Locate.dir x.d (ind x.F))
        ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
          let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
          let S : ℝ := transition r m x.d K x.F δ₀
          avg x.n m (fun σ => |(f.cut σ : ℝ)| ^ (k + 1)) ≤ M * S ^ (k + 1) ∧
          (∀ s : ℕ, s ≤ x.u + x.t - 1 →
            avg x.n m (fun σ => |(f.rowCut s σ : ℝ)| ^ (k + 1)) ≤ M * S ^ (k + 1)) ∧
          E2 (IU x.n m) (OV x.n m) (fun w w' =>
            |(co f.onOrders K ((x.d : ℤ) - K) ((r - 1) * L : ℕ) (L : ℤ) w w' : ℝ)| ^ (k + 1)) ≤
            M * S ^ (k + 1) := by
  obtain ⟨C, δc, C0, δc0, norm⟩ := location_cutoff_projection hr hξ0 hξ1
  obtain ⟨δm, M, δm0, M0, mom⟩ := score_clip_uniform_moments hr k C0.le
  obtain ⟨γf, γf0, geom⟩ := long_clip_at_cut hr
  obtain ⟨_, Td, γd, _, γd0, direction⟩ := normalized_location_scores hr hξ0 hξ1
  obtain ⟨Th, scale⟩ := range_three_scales hr hξ0 (ε := 1) one_pos
  refine ⟨M, min δc δm, M0, lt_min δc0 δm0, ?_⟩
  intro δ₀ δ0 hδ
  obtain ⟨Tn, γn, γn0, cNorm⟩ := norm δ₀ δ0 (hδ.trans (min_le_left _ _)) 1 one_pos
  obtain ⟨γm, γm0, moment⟩ := mom δ₀ δ0 (hδ.trans (min_le_right _ _))
  refine ⟨max (max Td Tn) Th, min (min γd γn) (min γf γm),
    lt_min (lt_min γd0 γn0) (lt_min γf0 γm0), ?_⟩
  intro x K₀ m K η hx hlog hwidth hn hη cut δ hδ0 hδ1 L c cross f S
  have hT := (le_max_left _ _).trans hx
  have hG := hη.trans (min_le_left _ _)
  have hG' := hη.trans (min_le_right _ _)
  have ⟨_, frame, _, _⟩ := geom cut (hG'.trans (min_le_left _ _))
  have hh := (scale x.toData ((le_max_right _ _).trans hx) hlog cut).2
  obtain ⟨_, _, hc, _, _, _⟩ :=
    direction x K₀ m K η ((le_max_left _ _).trans hT) hlog hwidth hn (hG.trans (min_le_left _ _)) cut
  have hNorm := (cNorm x K₀ m K η ((le_max_right _ _).trans hT) hlog hwidth hn
    (hG.trans (min_le_right _ _)) cut).1
  have cap : 4 * ((r : ℝ) - 1) * (δ * √(m : ℝ)) ≤ √(m : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hδ1 (Real.sqrt_nonneg (m : ℝ))]
  have main := moment cut (hG'.trans (min_le_right _ _)) hh frame hc
    (show 0 ≤ δ * √(m : ℝ) by positivity) cap cross hNorm
  refine ⟨main, ?_, ?_⟩
  · intro s hs
    rw [f.avg_rowCut frame hs (fun y => |(y : ℝ)| ^ (k + 1))]
    exact main
  · rw [f.avg_cut_orders frame cut.mn (fun y => |(y : ℝ)| ^ (k + 1))]
    exact main

end Last
