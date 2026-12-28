module

public import Chord.ChordEnvelope

@[expose] public section

/-! Apply the local variation argument and closed-interval persistence
to the excess over the chord. -/

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace Chord

theorem chordExcess_eventually_persists_left {n k : ℕ} (hk : k < n)
    {b f x : ℝ} (hb : b = k+f) (hf : f ∈ Ico 0 1) (hbx : b < x)
    (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hp : maximalQuotaTail (n+1) b x ∈ Ioo 0 1)
    (hku : (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (maximalQuotaTail (n+1) b x))
    (hX : 0 ≤ chordExcess hk b f x)
    (hnon : ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(n+1 : ℕ) ∧
        iidLowerTail (n+1) μ b = maximalQuotaTail (n+1) b x ∧
        ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ y in 𝓝[<] x, chordExcess hk b f x < chordExcess hk b f y := by
  let d := n+1
  let X := closedBinomialChord hk f
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  let m : I := ⟨x/(d : ℝ),(Ioo_subset_Icc_self
    ⟨div_pos hx.1 hd,(div_lt_one hd).mpr hx.2⟩)⟩
  have hm₀ : 0 < (m : ℝ) := div_pos hx.1 hd
  have hm₁ : (m : ℝ) < 1 := (div_lt_one hd).mpr hx.2
  have hxm : (d : ℝ)*(m : ℝ) = x := by dsimp only [m]; field_simp
  obtain ⟨μ,hμ,hμs,hμm,hμp,hμn⟩ := hnon
  have hmμ : (∫ z, z ∂μ) = m := hμm
  have hM : maximalQuotaTail d b x = maximizingIIDValue d b m := by
    unfold maximalQuotaTail
    rw [Set.projIcc_of_mem _ m.property]
  have hp' : iidLowerTail d μ b ∈ Ioo 0 1 := hμp.symm ▸ hp
  have hbelow : b < (d : ℝ)*(m : ℝ) := hxm.symm ▸ hbx
  have hku' : (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (iidLowerTail d μ b) := hμp.symm ▸ hku
  have hchord : binomialChord hk f (iidLowerTail d μ b) ≤ (d : ℝ)*(m : ℝ) := by
    have h := sub_nonneg.mp hX
    rw [hxm, hμp, ← closedBinomialChord_eq hk f hp]
    exact h
  have hmax : IsMaximizingIID d b (m : ℝ) μ := by
    intro ν _ hν hνm
    rw [hμp,hM]
    exact iidLowerTail_le_maximizingIIDValue ν hν hνm
  obtain ⟨L,_,hcontact⟩ := maximizingIID_supporting_line μ hμs hmμ hm₀ hm₁ hmax
  have hlocal := iid_chord_eventually_persists_left hk μ hμs hmμ hm₀ hm₁ hb hf hbelow
    hμn hcontact hp' hku' hchord
  have hshift : Tendsto (fun y => y-x) (𝓝[<] x) (𝓝[<] (0 : ℝ)) := by
    have h : ContinuousWithinAt (fun y : ℝ => y-x) (Iio x) x :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    have h' : MapsTo (fun y : ℝ => y-x) (Iio x) (Iio 0) := fun y hy => show y-x < 0 from sub_neg.mpr hy
    simpa only [sub_self] using h.tendsto_nhdsWithin h'
  have hnear : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo 0 x := Ioo_mem_nhdsLT hx.1
  filter_upwards [hshift.eventually hlocal,hnear] with y hy hyD
  obtain ⟨ν,hν,hνs,hνm,hνp,hgain⟩ := hy
  let m' : I := ⟨y/(d : ℝ),⟨div_nonneg hyD.1.le hd.le,(div_le_one hd).mpr
    (hyD.2.le.trans hx.2.le)⟩⟩
  have hνm' : (∫ z, z ∂ν) = (m' : ℝ) := by
    rw [hνm]
    change x/(d : ℝ)+(y-x)/(d : ℝ) = y/(d : ℝ)
    rw [← add_div]
    ring
  have hνM : iidLowerTail d ν b ≤ maximalQuotaTail d b y := by
    unfold maximalQuotaTail
    rw [Set.projIcc_of_mem _ m'.property]
    exact iidLowerTail_le_maximizingIIDValue ν hνs hνm'
  have hcomp := antitone_closedBinomialChord hk (Ico_subset_Icc_self hf) hνM
  rw [closedBinomialChord_eq hk f hνp] at hcomp
  change (d : ℝ)*(m : ℝ)-binomialChord hk f (iidLowerTail d μ b) <
    (d : ℝ)*(m : ℝ)+(y-x)-binomialChord hk f (iidLowerTail d ν b) at hgain
  rw [hxm,hμp,← closedBinomialChord_eq hk f hp,show x+(y-x) = y by ring] at hgain
  exact hgain.trans_le (sub_le_sub_left hcomp y)

theorem chordExcess_persists_on_interval {n k : ℕ} (hk : k < n)
    {b f a z : ℝ} (hb : b = k+f) (hf : f ∈ Ico 0 1) (haz : a < z)
    (hbₐ : b ≤ a) (ha₀ : 0 ≤ a) (hzd : z < (n+1 : ℕ))
    (hz : 0 ≤ chordExcess hk b f z)
    (hactive : ∀ x ∈ Ioc a z, chordExcess hk b f z ≤ chordExcess hk b f x →
      maximalQuotaTail (n+1) b x ∈ Ioo 0 1 ∧
        (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (maximalQuotaTail (n+1) b x) ∧
        ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
          (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(n+1 : ℕ) ∧
            iidLowerTail (n+1) μ b = maximalQuotaTail (n+1) b x ∧
            ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    chordExcess hk b f z < chordExcess hk b f a := by
  apply left_persistence_of_upperSemicontinuous haz
    ((upperSemicontinuous_chordExcess hk b (Ico_subset_Icc_self hf)).upperSemicontinuousOn (Icc a z))
  intro x hx he
  obtain ⟨hp,hku,hμ⟩ := hactive x hx he
  exact chordExcess_eventually_persists_left hk hb hf (hbₐ.trans_lt hx.1)
    ⟨ha₀.trans_lt hx.1,hx.2.trans_lt hzd⟩ hp hku (hz.trans he) hμ

end Chord
