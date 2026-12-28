module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! From a strict one-sided step to persistence on a closed interval. -/

open Filter Set
open scoped Topology

namespace Chord

theorem left_persistence_of_upperSemicontinuous {E : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hE : UpperSemicontinuousOn E (Icc a b))
    (hstep : ∀ x ∈ Ioc a b, E b ≤ E x → ∀ᶠ y in 𝓝[<] x, E x < E y) :
    E b < E a := by
  have hpropagate {z : ℝ} (hz₁ : a ≤ z) (hz₂ : z ≤ b) (hzE : E b ≤ E z) : E z ≤ E a := by
    let K := Icc a z ∩ E ⁻¹' Ici (E z)
    have hK : IsCompact K :=
      (hE.mono (Icc_subset_Icc_right hz₂)).isCompact_inter_preimage_Ici isCompact_Icc (E z)
    have hne : K.Nonempty := ⟨z,⟨hz₁,le_rfl⟩,show E z ≤ E z from le_rfl⟩
    obtain ⟨u,hu,hm⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
    have hua : u = a := by
      by_contra h
      have hau : a < u := hu.1.1.lt_of_ne (Ne.symm h)
      have huE : E z ≤ E u := hu.2
      have he : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo a u ∧ E u < E t :=
        (show ∀ᶠ t in 𝓝[<] u, t ∈ Ioo a u from Ioo_mem_nhdsLT hau).and (hstep u ⟨hau,hu.1.2.trans hz₂⟩ (hzE.trans huE))
      obtain ⟨t,ht,hEt⟩ := he.exists
      have htK : t ∈ K := ⟨⟨ht.1.le,ht.2.le.trans hu.1.2⟩,huE.trans hEt.le⟩
      exact ht.2.not_ge (hm htK)
    have huE : E z ≤ E u := hu.2
    simpa only [hua] using huE
  have hnear : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨y,hy,hEy⟩ := (hnear.and (hstep b ⟨hab,le_rfl⟩ le_rfl)).exists
  exact hEy.trans_le (hpropagate hy.1.le hy.2.le hEy.le)

theorem right_persistence_of_upperSemicontinuous {E : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hE : UpperSemicontinuousOn E (Icc a b))
    (hstep : ∀ x ∈ Ico a b, E a ≤ E x → ∀ᶠ y in 𝓝[>] x, E x < E y) :
    E a < E b := by
  have hpropagate {z : ℝ} (hz₁ : a ≤ z) (hz₂ : z ≤ b) (hzE : E a ≤ E z) :
      E z ≤ E b := by
    let K := Icc z b ∩ E ⁻¹' Ici (E z)
    have hK : IsCompact K :=
      (hE.mono (Icc_subset_Icc_left hz₁)).isCompact_inter_preimage_Ici isCompact_Icc (E z)
    have hne : K.Nonempty := ⟨z,⟨le_rfl,hz₂⟩,show E z ≤ E z from le_rfl⟩
    obtain ⟨u,hu,hm⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
    have hub : u = b := by
      by_contra h
      have hub := hu.1.2.lt_of_ne h
      have huE : E z ≤ E u := hu.2
      have he : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u b ∧ E u < E t :=
        (show ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u b from Ioo_mem_nhdsGT hub).and
          (hstep u ⟨hz₁.trans hu.1.1,hub⟩ (hzE.trans huE))
      obtain ⟨t,ht,hEt⟩ := he.exists
      have htK : t ∈ K := ⟨⟨hu.1.1.trans ht.1.le,ht.2.le⟩,huE.trans hEt.le⟩
      exact ht.1.not_ge (hm htK)
    have huE : E z ≤ E u := hu.2
    simpa only [hub] using huE
  have hnear : ∀ᶠ y in 𝓝[>] a, y ∈ Ioo a b := Ioo_mem_nhdsGT hab
  obtain ⟨y,hy,hEy⟩ := (hnear.and (hstep a ⟨le_rfl,hab⟩ le_rfl)).exists
  exact hEy.trans_le (hpropagate hy.1.le hy.2.le hEy.le)

end Chord
