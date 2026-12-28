module

public import Chord.ChordClosingSlopeBounds
public import Chord.ChordLevelDirection

@[expose] public section

/-! Choose the two secant slopes at finite quantile variances. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_mean_secants {d : ℕ} (hd : 0 < d)
    {m₀ m m₁ u v L α β : ℝ}
    (hm₀ : 0 < m₀) (hm : m₀ < m) (hm₁ : m < m₁) (hM : m₁ < 1)
    (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (hlower : ∀ x ∈ Icc m₀ m, α ≤ -levelDifferential d L x u (1,0) ∧
      -levelDifferential d L x u (1,0) < 1)
    (hupper : ∀ x ∈ Icc m m₁, -levelDifferential d L x v (1,0) ≤ β) :
    let G₀ (x : ℝ) := chordLevelDeficit d x (u/(d : ℝ)) L
    let G₁ (x : ℝ) := chordLevelDeficit d x (v/(d : ℝ)) L
    ∃ lo hi : ℝ, α ≤ lo ∧ lo < 1 ∧ hi ≤ β ∧
      G₀ m = G₀ m₀-lo*(m-m₀) ∧ G₁ m = G₁ m₁+hi*(m₁-m) := by
  intro G₀ G₁
  have hD (x w : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) :
      HasDerivAt (fun x => chordLevelDeficit d x (w/(d : ℝ)) L)
        (levelDifferential d L x w (1,0)) x := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hx hw hL).hasFDerivAt
    have hi : HasDerivAt (fun z : ℝ => (z,w)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x w)
    exact h.comp_hasDerivAt x hi
  apply chord_mean_secants hm hm₁ _ _ hlower hupper
  · intro t ht
    simpa only [neg_neg] using hD t u ⟨hm₀.trans_le ht.1,ht.2.trans_lt (hm₁.trans hM)⟩ hu
  · intro t ht
    simpa only [neg_neg] using hD t v ⟨(hm₀.trans hm).trans_le ht.1,ht.2.trans_lt hM⟩ hv

end Chord.AnalyticKernel
