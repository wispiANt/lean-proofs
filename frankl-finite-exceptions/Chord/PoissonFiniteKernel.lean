module

public import Chord.IIDKernelAssembly
public import Chord.PoissonChordTransfer
public import Chord.PoissonApproximationBoundary

@[expose] public section

/-! Specialize the finite envelope and the finite challenge to the two
Poisson limit arguments. -/

open MeasureTheory Set

namespace Chord

set_option maxHeartbeats 420000 in
theorem finiteChordEnvelope_of_kernel (hK : ChordKernelCondition) : FiniteChordEnvelope := by
  intro d k hk hd ρ hρp hρ f x p hk₀ hf hp hmean hxd hbx hAlt hChord
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let d := n+1
  let b := (k : ℝ)+f
  let m := x/(d : ℝ)
  let δ := x-b
  have hkn : k < n := by omega
  have hd₀ : (0 : ℝ) < d := by dsimp [d]; positivity
  have hb₀ : 0 ≤ b := add_nonneg (Nat.cast_nonneg _) hf.1
  have hx : x ∈ Ioo 0 (d : ℝ) := ⟨hb₀.trans_lt hbx,hxd⟩
  have hxm : (d : ℝ)*m = x := mul_div_cancel₀ _ hd₀.ne'
  have hm : (∫ y, y ∂ρ) = m := by
    apply (eq_div_iff hd₀.ne').mpr
    rw [mul_comm]
    exact hmean.symm
  have hm₀ := div_pos hx.1 hd₀
  have hm₁ := (div_lt_one hd₀).mpr hxd
  have hP := quotaChordLevel_spec hkn hf hx
  have hLevel : quotaChordLevel hkn hf x ≤ p := by
    by_contra! h
    have hh := closedBinomialChord_strictAntiOn hkn hf (Ioo_subset_Icc_self hp)
      (Ioo_subset_Icc_self hP.1) h
    rw [hP.2,closedBinomialChord_eq hkn f hp] at hh
    exact hh.not_ge hChord
  have hδ₀ : 0 < δ := sub_pos.mpr hbx
  have hStar : (∀ j ≤ k, binCDF d j (((j : ℝ)+δ)/(d : ℝ)) ≤ p) → quotaStar d k δ ≤ p := by
    intro hs
    obtain ⟨j,hjk,hj⟩ := exists_quotaStar_rank d k δ
    exact hj.trans_le (hs j hjk)
  have hbig {g : ℝ} (hg : g ∈ Ioo 0 1) (hbg : b = k+g) (hδ : 1 ≤ δ)
      (hfBig : 2*((b+1)/(d : ℝ)) < g*(1+1/(d : ℝ))) :
      iidLowerTail d ρ b < quotaChordLevel hkn (Ioo_subset_Ico_self hg) x := by
    have hδ' : 1 ≤ (d : ℝ)*m-b := hxm.symm ▸ hδ
    have hh := iid_chord_large_deficit_of_kernel hK hd hk₀ hkn ρ hρ hm hm₀ hm₁
      hbg hg hδ' hfBig
    rwa [hxm] at hh
  rcases hAlt with hs | ⟨hδ,hfBig⟩
  · by_cases hδ : 1 ≤ δ
    · by_cases hfBig : 2*((b+1)/(d : ℝ)) < f*(1+1/(d : ℝ))
      · have hf₀ : 0 < f := pos_of_mul_pos_left ((by positivity : 0 < 2*((b+1)/(d : ℝ))).trans hfBig)
          (by positivity)
        exact (hbig ⟨hf₀,hf.2⟩ rfl hδ hfBig).le.trans hLevel
      · have hfsmall : f*(1+1/(d : ℝ)) ≤ 2*(b+1)/(d : ℝ) := by
          rw [mul_div_assoc]
          exact le_of_not_gt hfBig
        have he : m-f/(d : ℝ) = ((k : ℝ)+δ)/(d : ℝ) := by
          dsimp only [m,δ,b]
          rw [← sub_div,show x-f = (k : ℝ)+(x-((k : ℝ)+f)) by ring]
        have hh := iid_fractional_deficit_ge_one_le hkn.le ρ hρ hm hm₀ hm₁ rfl hf
          (hxm.symm ▸ hδ) hfsmall
        rw [he] at hh
        exact hh.trans (hs k le_rfl)
    · rcases hf.1.eq_or_lt with hf₀ | hf₀
      · have he : b = (k : ℝ) := by dsimp [b]; rw [← hf₀,add_zero]
        have hδeq : (d : ℝ)*m-k = δ := by dsimp only [δ]; rw [hxm,he]
        have hh := iidIntegerDeficitLtOne_le_star hkn ρ hρ hm hm₀ hm₁ (hδeq.symm ▸ hδ₀)
          (hδeq.symm ▸ lt_of_not_ge hδ)
        rw [hδeq,← he] at hh
        exact hh.trans (hStar hs)
      · have hh := maximalQuotaTail_lt_fractional_envelope hK hd hk₀ hkn (b := b) rfl
          ⟨hf₀,hf.2⟩ ⟨hδ₀,lt_of_not_ge hδ⟩
        have hproj : x/(d : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hm₀.le,hm₁.le⟩
        have hle : iidLowerTail d ρ b ≤ maximalQuotaTail d b x := by
          unfold maximalQuotaTail
          rw [Set.projIcc_of_mem _ hproj]
          exact iidLowerTail_le_maximizingIIDValue ρ hρ hm
        exact hle.trans (hh.le.trans (max_le hLevel (hStar hs)))
  · have wf : 2*((b+1)/(d : ℝ)) < f*(1+1/(d : ℝ)) := by
      rw [← mul_div_assoc]
      exact hfBig
    have hf₀ : 0 < f := pos_of_mul_pos_left ((by positivity : 0 < 2*((b+1)/(d : ℝ))).trans wf)
      (by positivity)
    exact (hbig ⟨hf₀,hf.2⟩ rfl hδ wf).le.trans hLevel

theorem poisson_weak_bound_of_chordKernelCondition (hK : ChordKernelCondition)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l) (ν : Measure ℝ)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hν : Integrable (fun w : ℝ => w) ν)
    (S : Ω → ℝ) (hlaw : PoissonSum P c ν S) :
    P.real {ω | S ω ≤ (∫ w, w ∂ν)-l} ≤ Vinf c l := by
  apply PoissonApproximation.lower_tail_of_finite_bound_all _ hc hl P ν hs hν S hlaw
  exact finiteTailBound_of_iid (fun {_} hd {_ _ _} hc hl P hP Y hY hi hE hR hm =>
    let := hP
    (iid_bound_of_chordKernelCondition hK P hd hc hl Y hY hi hE hR hm).1)

end Chord
