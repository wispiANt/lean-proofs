module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Joined.WindowMerge.RankedScoreCap

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

/-- One rank and an independent tie probability attain an admissible
cutoff mean on an arbitrary probability space. -/
theorem measured_ranked_score_cap_mean {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → ℝ → Prop)
    (rank : Ω → ℝ → ℕ) (lo hi μ : ℝ) (m : ℕ) (hm : 0 < m)
    (hr : ∀ x z, z ∈ Icc lo hi → rank x z < m)
    (hI : ∀ j, Integrable (fun x => rankedScoreCutoff (P x) (rank x) lo hi j) ν)
    (hlo : lo ≤ μ) (hhi : μ ≤ ∫ x, parentClipCutoff (P x) lo hi ∂ν) :
    ∃ j < m, ∃ p : ℝ, p ∈ Icc 0 1 ∧
      (∫ x, (1-p)*parentClipCutoff (scoreRankTieTest (P x) (rank x) j false) lo hi +
        p*parentClipCutoff (scoreRankTieTest (P x) (rank x) j true) lo hi ∂ν) = μ := by
  let M (k : ℕ) := ∫ x, rankedScoreCutoff (P x) (rank x) lo hi (m-k) ∂ν
  have h₀ : M 0 = lo := by
    simp only [M,Nat.sub_zero,ranked_score_cutoff_past_last (P _) (rank _) lo hi m
      (hr _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have h₁ : M m = ∫ x, parentClipCutoff (P x) lo hi ∂ν := by
    simp only [M,Nat.sub_self,ranked_score_cutoff_zero]
  obtain ⟨k,hkm,p,hp₀,hp₁,hp⟩ :=
    score_cap_mean_interpolate M m hm μ (by rwa [h₀]) (by rwa [h₁])
  let j := m-(k+1)
  have hj : j+1 = m-k := by omega
  refine ⟨j,by omega,p,⟨hp₀,hp₁⟩,?_⟩
  simp only [score_rank_tie_cutoff,Bool.false_eq_true,ite_false,ite_true,hj]
  rw [integral_add ((hI (m-k)).const_mul _) ((hI j).const_mul _),integral_const_mul,integral_const_mul]
  exact hp

end
end WindowMerge
