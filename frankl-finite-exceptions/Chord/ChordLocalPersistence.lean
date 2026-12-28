module

public import Chord.ChordIIDPersistence
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

open MeasureTheory Set Filter
open scoped unitInterval Topology

namespace Chord

theorem eventually_increase_left_of_negative_derivative {F : ℝ → ℝ} {s : ℝ}
    (hF : HasDerivAt F s 0) (hs : s < 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), F 0 < F t := by
  have h := hF.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
  have hh : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope F 0 t ∈ Iio 0 := h (Iio_mem_nhds hs)
  filter_upwards [hh, self_mem_nhdsWithin] with t h₁ h₂
  change slope F 0 t < 0 at h₁
  change t < 0 at h₂
  rw [slope_def_field,sub_zero] at h₁
  have h := (div_lt_iff_of_neg h₂).mp h₁
  linarith

theorem iid_chord_eventually_persists_left {n k : ℕ} (hk : k < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {m : I} {b f L : ℝ}
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1) (hb : b = k+f)
    (hf : f ∈ Ico 0 1) (hbelow : b < (n+1 : ℕ)*(m : ℝ))
    (hnon : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-(m : ℝ)))
    (hp : iidLowerTail (n+1) μ b ∈ Ioo 0 1)
    (hku : (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (iidLowerTail (n+1) μ b))
    (hchord : binomialChord hk f (iidLowerTail (n+1) μ b) ≤ (n+1 : ℕ)*(m : ℝ)) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧
      (∫ y, y ∂ν) = m+t/(n+1 : ℕ) ∧ iidLowerTail (n+1) ν b ∈ Ioo 0 1 ∧
      (n+1 : ℕ)*(m : ℝ)-binomialChord hk f (iidLowerTail (n+1) μ b) <
        (n+1 : ℕ)*(m : ℝ)+t-binomialChord hk f (iidLowerTail (n+1) ν b) := by
  let p := iidLowerTail (n+1) μ b
  let X := binomialChord hk f
  let x := (n+1 : ℕ)*(m : ℝ)
  obtain ⟨hL,hV⟩ := quota_slope_and_variance_pos μ hμ hm hbelow hp.1 hcontact
  have hn : ¬ ∀ᵐ y ∂μ, y = (m : ℝ) := by
    intro h
    have hh := integral_congr_ae (h.mono (fun y hy => show (y-(m : ℝ))^2 = 0 by simp [hy]))
    rw [integral_zero] at hh
    linarith only [hV,hh]
  obtain ⟨a,ha,a',ha',F,F',hF,_,hFd,_,hpert⟩ :=
    iid_two_sided_mean_perturbation μ hμ hm hn hcontact
  have hs : 1/L < -deriv X p :=
    iid_chord_inverse_slope_lt hk μ hμ hm hm₀ hm₁ hb hf hbelow hnon hcontact hp hku hchord
  have hXd : HasDerivAt X (deriv X p) (F 0) := by
    rw [hF]
    exact (hasDerivAt_binomialChord hk f hp).deriv ▸ hasDerivAt_binomialChord hk f hp
  have hd : HasDerivAt (fun t => x+t-X (F t)) (1-deriv X p*(-L)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add x).sub (hXd.comp 0 hFd))
  have hsign : 1-deriv X p*(-L) < 0 := by
    have h := (div_lt_iff₀ hL).mp hs
    linarith only [h]
  have he : ∀ᶠ t in 𝓝[<] (0 : ℝ), F t ∈ Ioo 0 1 := by
    have hp' : F 0 ∈ Ioo 0 1 := hF.symm ▸ hp
    have hen := hFd.continuousAt (isOpen_Ioo.mem_nhds hp')
    exact nhdsWithin_le_nhds hen
  filter_upwards [eventually_increase_left_of_negative_derivative hd hsign, Ioo_mem_nhdsLT ha, he]
    with t ht ht' htF
  obtain ⟨ν,hν,hνs,hνm,hνp⟩ := hpert t ⟨ht'.1.le,ht'.2.le.trans ha'.le⟩
  rw [ite_eq_left ht'.2.le] at hνp
  refine ⟨ν,hν,hνs,hνm,hνp ▸ htF,?_⟩
  simpa only [add_zero,hF,hνp] using ht

end Chord
