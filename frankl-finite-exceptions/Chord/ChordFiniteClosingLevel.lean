module

public import Chord.ChordLevelReciprocalInterpolation
public import Chord.FirstLevelContact

@[expose] public section

/-! At the comparison variance the finite level remains strictly
above the quota deficit, as required by the reciprocal interpolation. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_above_one_persists {d : ℕ} (hd : 0 < d)
    {m L u v : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L) (hu : 0 < u)
    (hG : 1 < chordLevelDeficit d m (u/(d : ℝ)) L) (huv : u ≤ v) :
    1 < chordLevelDeficit d m (v/(d : ℝ)) L := by
  let G (t : ℝ) := -chordLevelDeficit d m (t/(d : ℝ)) L
  let D (t : ℝ) := levelDifferential d L m t (0,1)
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hD (t : ℝ) (ht : u ≤ t) : HasDerivAt G (-D t) t := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hm' (hu.trans_le ht) hL).hasFDerivAt
    have hi : HasDerivAt (fun r : ℝ => (m,r)) (0,1) t :=
      (hasDerivAt_const t m).prodMk (hasDerivAt_id t)
    exact (h.comp_hasDerivAt t hi).neg
  have hc : ContinuousOn G (Icc u v) :=
    fun t ht => (hD t ht.1).continuousAt.continuousWithinAt
  have hG₀ : G u < -1 := neg_lt_neg hG
  have h := lt_level_on_Icc_of_deriv_neg_at_level hc hG₀ (fun t ht hEq => by
    have hδ : chordLevelDeficit d m (t/(d : ℝ)) L = 1 := neg_injective hEq
    have h := finiteChordLevel_varianceDerivative_pos hd hm (hu.trans ht.1) hL
      (by linarith only [hδ,hm.1])
    exact ⟨_,neg_lt_zero.mpr h,hD t ht.1.le⟩) v ⟨huv,le_rfl⟩
  exact neg_lt_neg_iff.mp h

theorem finiteChordLevel_above_deficit_persists {d : ℕ} (hd : 0 < d)
    {m L u w v δ : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L)
    (hu : 0 < u) (hw : 0 < w) (hwv : w ≤ v) :
    let G (t : ℝ) := chordLevelDeficit d m (t/(d : ℝ)) L
    δ < G w → ((u < w ∧ G u ≤ δ) ∨ δ = 1) → δ < G v := by
  intro G hG hBranch
  rcases lt_or_eq_of_le hwv with hwv' | rfl
  · rcases hBranch with ⟨huw,hGu⟩ | rfl
    · have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have h := chordLevelDeficit_persists hd hm (div_pos hu hd')
        ((div_lt_div_iff_of_pos_right hd').mpr huw)
        ((div_lt_div_iff_of_pos_right hd').mpr hwv') hL (hGu.trans_lt hG)
      exact hG.trans_le h
    · exact finiteChordLevel_above_one_persists hd hm hL hw hG hwv
  · exact hG

end Chord.AnalyticKernel
