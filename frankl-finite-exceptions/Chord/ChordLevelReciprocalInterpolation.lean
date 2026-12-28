module

public import Chord.ChordReciprocalCurvatureCriterion
public import Chord.ChordClosingLevelInterpolation

@[expose] public section

/-! Interpolation for the finite level, conditional on the curvature
estimate throughout its positive-derivative region. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_reciprocal_interpolation {d : ℕ} (hd : 0 < d)
    {m L u v x θ δ : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L)
    (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v) (huv : u < v)
    (hθ : θ ∈ Icc 0 1) (hrec : x⁻¹ = (1-θ)*u⁻¹+θ*v⁻¹)
    (hcurv : ∀ t ∈ Ioo u v, 0 < levelDifferential d L m t (0,1) →
      0 ≤ t^2*deriv (fun r => levelDifferential d L m r (0,1)) t+
        2*t*levelDifferential d L m t (0,1))
    (hx : δ < chordLevelDeficit d m (x/(d : ℝ)) L)
    (hbranch : chordLevelDeficit d m (u/(d : ℝ)) L < chordLevelDeficit d m (x/(d : ℝ)) L ∨ δ = 1) :
    δ < (1-θ)*chordLevelDeficit d m (u/(d : ℝ)) L+
      θ*chordLevelDeficit d m (v/(d : ℝ)) L := by
  let G (t : ℝ) := chordLevelDeficit d m (t/(d : ℝ)) L
  let D (t : ℝ) := levelDifferential d L m t (0,1)
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hm' ht hL).hasFDerivAt
    have hi : HasDerivAt (fun r : ℝ => (m,r)) (0,1) t := (hasDerivAt_const t m).prodMk (hasDerivAt_id t)
    exact h.comp_hasDerivAt t hi
  have hD' (t : ℝ) (ht : 0 < t) : HasDerivAt D (deriv D t) t :=
    (differentiableAt_finiteChordLevel_varianceSlope hd hm' ht hL).hasDerivAt
  have hMono (a b : ℝ) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) (hab : a ≤ b)
      (haD : 0 < a^2*D a) : a^2*D a ≤ b^2*D b :=
    chord_positive_weighted_derivative_mono (hu.trans_le ha.1) hab
      (fun t ht => hD' t (hu.trans_le (ha.1.trans ht.1)))
      (fun t ht => hcurv t ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩) haD
  apply chord_closing_interp_of_level hu hux hxv hθ hrec
    (fun t ht => hD t (hu.trans_le ht.1)) hMono hx huv
  refine hbranch.imp id ?_
  intro hδ
  refine ⟨hδ,fun t ht hG => ?_⟩
  exact finiteChordLevel_varianceDerivative_pos hd hm (hu.trans_le ht.1) hL
    ((sub_le_self 1 hm.1.le).trans hG)

end Chord.AnalyticKernel
