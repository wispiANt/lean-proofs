module

public import Chord.FirstLevelContact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Set

namespace Chord

theorem chord_mean_lower_segment {G slope : ℝ → ℝ}
    {lo hi δ₀ : ℝ} (hhi : hi ≤ 1/2)
    (hstart : G lo = δ₀) (hD : ∀ x ∈ Icc lo hi, HasDerivAt G (-slope x) x)
    (hcap : ∀ x ∈ Icc lo hi, slope x < 1)
    (hδ₀ : δ₀ ≤ 109/100)
    (hstrip : ∀ x ∈ Icc lo hi, 2/3-(2/5)*x < δ₀-(x-lo))
    (hlower : ∀ x ∈ Icc lo hi, G x ∈ Icc (2/3-(2/5)*x) δ₀ →
      (458/1000)-(23/100)*G x-(8/100)*x ≤ slope x) :
    ∀ x ∈ Icc lo hi, 2/3-(2/5)*x < G x ∧ G x ≤ δ₀ ∧ 0 < slope x ∧ slope x < 1 := by
  have hG : ContinuousOn G (Icc lo hi) :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hbound (x : ℝ) (hx : x ∈ Icc lo hi) : δ₀-(x-lo) ≤ G x := by
    have hM (t : ℝ) (ht : t ∈ Ioo lo x) : HasDerivAt (fun y => G y+y) (1-slope t) t := by
      have h := (hD t ⟨ht.1.le,ht.2.le.trans hx.2⟩).add (hasDerivAt_id t)
      change HasDerivAt (fun y : ℝ => G y+y) (-slope t+1) t at h
      rwa [add_comm,← sub_eq_add_neg] at h
    have hg : MonotoneOn (fun t => G t+t) (Icc lo x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (hG.mono (Icc_subset_Icc_right hx.2)).add continuous_id.continuousOn
      · rw [interior_Icc]
        exact fun t ht => (hM t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hM t ht).deriv]
        exact sub_nonneg.mpr (hcap t ⟨ht.1.le,ht.2.le.trans hx.2⟩).le
    have hm := hg ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1
    linarith only [hm,hstart]
  have hstrict (x : ℝ) (hx : x ∈ Icc lo hi) : 2/3-(2/5)*x < G x :=
    (hstrip x hx).trans_le (hbound x hx)
  have hbar : ∀ x ∈ Icc lo hi, G x ≤ δ₀ := by
    apply le_level_on_Icc_of_deriv_neg_at_level hG hstart.le
    intro x hx hx'
    have hS := hlower x hx ⟨(hstrict x hx).le,hx'.le⟩
    have hs : 0 < slope x := by
      have hx₁ := hx.2.trans hhi
      linarith only [hS,hx',hδ₀,hx₁]
    exact ⟨-slope x,neg_lt_zero.mpr hs,hD x hx⟩
  intro x hx
  have hp := hlower x hx ⟨(hstrict x hx).le,hbar x hx⟩
  exact ⟨hstrict x hx,hbar x hx,by linarith only [hp,(hbar x hx).trans hδ₀,hx.2.trans hhi],hcap x hx⟩

end Chord
