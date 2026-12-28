module

public import Chord.ChordClosingSlopeBounds
public import Chord.ChordLowDeficitVarianceSign

@[expose] public section

/-! The positive lower variance bound implies the secant estimate
used to close the finite chord comparison. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_variance_secant_lower {d : ℕ} (hd : 0 < d)
    {m L u v : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L)
    (hu : 0 < u) (huv : u ≤ v) :
    let G (t : ℝ) := chordLevelDeficit d m (t/(d : ℝ)) L
    let D (t : ℝ) := levelDifferential d L m t (0,1)
    let B (δ : ℝ) := -(38/100)+(472/1000)*δ+(155/1000)*m
    (∀ t ∈ Icc u v, (2-m)/3 ≤ G t → B (G t) ≤ t*D t) →
    0 < B (G u) → B (G u)/v*(v-u) ≤ G v-G u := by
  intro G D B hB hE
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hD (t : ℝ) (ht : t ∈ Icc u v) : HasDerivAt G (D t) t := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hm' (hu.trans_le ht.1) hL).hasFDerivAt
    have hI : HasDerivAt (fun s : ℝ => (m,s)) (0,1) t :=
      (hasDerivAt_const t m).prodMk (hasDerivAt_id t)
    exact h.comp_hasDerivAt t hI
  apply chord_level_secant_lower hu huv hE hD
  intro t ht hG
  have hGu : (2-m)/3 ≤ G u := by
    by_contra! hn
    dsimp only [B] at hE
    linarith only [hE,hn,hm.1]
  have hs := hB t ht (hGu.trans hG)
  dsimp only [B] at hs ⊢
  linarith only [hs]

end Chord.AnalyticKernel
