module

public import Chord.ChordTie
public import Chord.FractionalStarPersistence

@[expose] public section

/-! Endpoint bounds and attainment for the fractional star–chord envelope. -/

open MeasureTheory Set
open scoped unitInterval

namespace Chord

theorem iid_fractional_bernoulli_lt_chord {n k : ℕ} (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    {b f x : ℝ} (hb : b = k+f) (hf : f ∈ Ioo 0 1) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hm : (∫ y, y ∂μ) = x/(n+1 : ℕ)) :
    iidLowerTail (n+1) μ b < quotaChordLevel hk (Ioo_subset_Ico_self hf) x := by
  let d := n+1
  have hd : 0 < (d : ℝ) := hx.1.trans hx.2
  have h₀ := div_pos hx.1 hd
  have h₁ := (div_lt_one hd).mpr hx.2
  let m : I := ⟨x/(d : ℝ),h₀.le,h₁.le⟩
  have hX := closedBinomialChord_gt_total_of_bernoulli hk μ hμ (m := m) hm h₀ h₁ hb hf
  have hX' : x < closedBinomialChord hk f (iidLowerTail d μ b) :=
    (mul_div_cancel₀ x hd.ne') ▸ hX
  obtain ⟨_,hlevel⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
  by_contra! h
  have ht := antitone_closedBinomialChord hk ⟨hf.1.le,hf.2.le⟩ h
  rw [hlevel] at ht
  exact hX'.not_ge ht

theorem maximalQuotaTail_attained_fractional_nonBern {n k : ℕ} (hk : k < n)
    {b f x : ℝ} (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) (hbx : b < x)
    (hle : quotaChordLevel hk (Ioo_subset_Ico_self hf) x ≤ maximalQuotaTail (n+1) b x) :
    maximalQuotaTail (n+1) b x ∈ Ioo 0 1 ∧
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(n+1 : ℕ) ∧
      iidLowerTail (n+1) μ b = maximalQuotaTail (n+1) b x ∧
      IsMaximizingIID (n+1) b (x/(n+1 : ℕ)) μ ∧
      ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ) := by
  let d := n+1
  have hd : 0 < (d : ℝ) := hx.1.trans hx.2
  let m := x/(d : ℝ)
  have hxm : (d : ℝ)*m = x := mul_div_cancel₀ _ hd.ne'
  obtain ⟨μ,hμp,hμ,hm,hp,hmax⟩ := maximalQuotaTail_attained (d := d) (b := b) hx
  let := hμp
  have hn : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ) := by
    intro h
    exact (iid_fractional_bernoulli_lt_chord hk μ h hb hf hx hm).not_ge (hle.trans_eq hp.symm)
  have hp₁ : maximalQuotaTail d b x < 1 := by
    let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := b)
      (by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,hxm,hbx])
    rw [← hp]
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  exact ⟨⟨((quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx).1.1).trans_le hle,hp₁⟩,
    μ,hμp,hμ,hm,hp,hmax,hn⟩

theorem maximalQuotaTail_lt_at_fractional_tie {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n) {b f x : ℝ}
    (hb : b = k+f) (hf : f ∈ Ioo 0 1) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hδ : x-b ∈ Ioo (0 : ℝ) 1)
    (ht : quotaChordLevel hk (Ioo_subset_Ico_self hf) x = quotaStar (n+1) k (x-b)) :
    maximalQuotaTail (n+1) b x < quotaChordLevel hk (Ioo_subset_Ico_self hf) x := by
  by_contra! h
  obtain ⟨hp,μ,hμp,hμ,hm,hp',hmax,hn⟩ :=
    maximalQuotaTail_attained_fractional_nonBern hk hb hf hx (sub_pos.mp hδ.1) h
  let := hμp
  have hD := hx.1.trans hx.2
  have hxm : (n+1 : ℕ)*(x/(n+1 : ℕ)) = x := mul_div_cancel₀ _ hD.ne'
  have hm₀ := div_pos hx.1 hD
  have hm₁ := (div_lt_one hD).mpr hx.2
  obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  have hh := iid_star_chord_tie_strict hK hd hk₀ hk μ hμ hm hm₀ hm₁ hb hf
    (hxm.symm ▸ hδ) (hp'.symm ▸ hp.2) hC hn (hxm.symm ▸ ht)
  rw [hxm,hp'] at hh
  exact hh.not_ge h

theorem maximalQuotaTail_lt_star_at_fractional_endpoint {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n) {b f : ℝ}
    (hb : b = k+f) (hf : f ∈ Ioo 0 1) (hx : b+1 ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hCS : quotaChordLevel hk (Ioo_subset_Ico_self hf) (b+1) ≤ quotaStar (n+1) k 1) :
    maximalQuotaTail (n+1) b (b+1) < quotaStar (n+1) k 1 := by
  by_cases hfBig : 2*((b+1)/(n+1 : ℕ)) < f*(1+1/(n+1 : ℕ))
  · exact (maximalQuotaTail_lt_chord_at_unit_deficit hK hd hk₀ hk hb hf hx hfBig).trans_le hCS
  · by_contra! hs
    have h := hCS.trans hs
    obtain ⟨_,μ,hμp,hμ,hm,hp,_,hn⟩ :=
      maximalQuotaTail_attained_fractional_nonBern hk hb hf hx (lt_add_one b) h
    let := hμp
    have hD := hx.1.trans hx.2
    let m := (b+1)/(n+1 : ℕ)
    have hxm : (n+1 : ℕ)*m = b+1 := mul_div_cancel₀ _ hD.ne'
    have hmf : m-f/(n+1 : ℕ) = ((k : ℝ)+1)/(n+1 : ℕ) := by
      dsimp only [m]
      rw [← sub_div,hb,show (k : ℝ)+f+1-f = k+1 by ring]
    have hD₁ : 1 ≤ (n+1 : ℕ)*m-b := by rw [hxm]; linarith
    have hsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ) := by
      rw [mul_div_assoc]
      exact le_of_not_gt hfBig
    have hh := iid_fractional_deficit_ge_one_strict hk.le μ hμ hm (div_pos hx.1 hD)
      ((div_lt_one hD).mpr hx.2) hb (Ioo_subset_Ico_self hf) hD₁ hsmall hn
    rw [hmf,hp] at hh
    exact (hh.trans_le (le_quotaStar (d := n+1) (k := k) le_rfl 1)).not_ge hs

end Chord
