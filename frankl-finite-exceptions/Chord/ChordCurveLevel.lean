module

public import Chord.ChordCurveExistence
public import Chord.RatioVarianceLevel

@[expose] public section

open Set

namespace Chord

theorem chordTiltRatio_strictAntiOn {d : ℕ} {m v : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hv : 0 < v) :
    StrictAntiOn (fun t => chordTiltRatio d m t v) (curveDeficitInterval d m) := by
  intro x hx y hy hxy
  exact J_ratio_strict_antitone_deficit hm.1 hm.2 hv hxy
    (by push_cast; linarith only [hx.1]) (by push_cast; linarith only [hy.2])

noncomputable def chordLevelDeficit (d : ℕ) (m v L : ℝ) : ℝ := by
  classical
  exact if h : ∃ δ ∈ curveDeficitInterval d m, chordTiltRatio d m δ v = L then
    Classical.choose h else 0

theorem chordLevelDeficit_spec {d : ℕ} (hd : 0 < d) {m v L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) (hL : 0 < L) :
    chordLevelDeficit d m v L ∈ curveDeficitInterval d m ∧
      chordTiltRatio d m (chordLevelDeficit d m v L) v = L := by
  obtain ⟨δ,hδ,_⟩ := existsUnique_chordTiltRatio_level hd hm hv hL
  have h : ∃ δ ∈ curveDeficitInterval d m, chordTiltRatio d m δ v = L := ⟨δ,hδ.1,hδ.2⟩
  unfold chordLevelDeficit
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem chordLevelDeficit_le_iff {d : ℕ} (hd : 0 < d) {m v L δ : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) (hL : 0 < L)
    (hδ : δ ∈ curveDeficitInterval d m) :
    chordLevelDeficit d m v L ≤ δ ↔ chordTiltRatio d m δ v ≤ L := by
  have ⟨hG,h⟩ := chordLevelDeficit_spec hd hm hv hL
  have hR := chordTiltRatio_strictAntiOn (d := d) hm hv
  have hh := hR.le_iff_ge hδ hG
  rw [h] at hh
  exact hh.symm

theorem chordLevelDeficit_persists {d : ℕ} (hd : 0 < d) {m v₀ v₁ v₂ L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hv₀ : 0 < v₀) (hv₁ : v₀ < v₁) (hv₂ : v₁ < v₂)
    (hL : 0 < L) (horder : chordLevelDeficit d m v₀ L < chordLevelDeficit d m v₁ L) :
    chordLevelDeficit d m v₁ L ≤ chordLevelDeficit d m v₂ L := by
  let δ := chordLevelDeficit d m v₁ L
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have h₁ := chordLevelDeficit_spec hd hm' (hv₀.trans hv₁) hL
  have h₂ := chordLevelDeficit_spec hd hm' ((hv₀.trans hv₁).trans hv₂) hL
  have h₀ := chordLevelDeficit_spec hd hm' hv₀ hL
  change δ ∈ curveDeficitInterval d m ∧ chordTiltRatio d m δ v₁ = L at h₁
  change chordLevelDeficit d m v₀ L < δ at horder
  have hleft : chordTiltRatio d m δ v₀ < L :=
    h₀.2 ▸ chordTiltRatio_strictAntiOn hm' hv₀ h₀.1 h₁.1 horder
  have hmax := J_ratio_endpoint_low_mean (d := d) (δ := δ) hm.1 hm.2 hv₀ hv₁ hv₂
    (by push_cast; linarith only [h₁.1.1]) (by push_cast; linarith only [h₁.1.2])
  change chordTiltRatio d m δ v₁ ≤ max (chordTiltRatio d m δ v₀) (chordTiltRatio d m δ v₂) at hmax
  rw [h₁.2] at hmax
  have hright := (le_max_iff.mp hmax).resolve_left hleft.not_ge
  by_contra hno
  have hlt := lt_of_not_ge hno
  have hanti := chordTiltRatio_strictAntiOn hm' ((hv₀.trans hv₁).trans hv₂) h₂.1 h₁.1 hlt
  change chordTiltRatio d m δ v₂ < chordTiltRatio d m (chordLevelDeficit d m v₂ L) v₂ at hanti
  rw [h₂.2] at hanti
  exact hanti.not_ge hright

end Chord
