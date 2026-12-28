module

public import Chord.IIDShiftedEnvelopeCompactness
public import Chord.IIDFractionalLocalExcess

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

private theorem shifted_binomial_pos {n k : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < binCDF (n+1) k q := by
  unfold binCDF
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos k),by simpa using pow_pos (sub_pos.mpr hq₁) (n+1)⟩

private theorem iid_fractional_envelope_step {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ico (0 : ℝ) 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ))
    (hmax : IsMaximizingIID (n+1) b m μ)
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hmatch : binCDF (n+1) k (m-f/(n+1 : ℕ)) ≤ iidLowerTail (n+1) μ b) :
    (n+1 : ℕ)*m-b ≠ 1 ∧
      ∀ l < m, ∃ m' ∈ Ioo l m, ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂ν) = m' ∧
        iidLowerTail (n+1) μ b-binCDF (n+1) k (m-f/(n+1 : ℕ)) <
          iidLowerTail (n+1) ν b-binCDF (n+1) k (m'-f/(n+1 : ℕ)) := by
  let d := n+1
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hb' : b < (d : ℝ)*m := by linarith only [hδ]
  have hz₀ : 0 ≤ m-f/(d : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    linarith only [hb',hb,Nat.cast_nonneg (α := ℝ) k]
  have hz₁ := (sub_le_self m (div_nonneg hf.1 hd.le)).trans_lt hm₁
  have hp₀ := (shifted_binomial_pos hz₀ hz₁).trans_le hmatch
  let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
  have hp₁ : iidLowerTail d μ b < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := b) (by simpa [d] using hb')
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  have h := iid_fractional_quota_slope hk μ hμ hm hm₀ hm₁ hb (Ico_subset_Icc_self hf)
    hδ hfsmall hp₀ hp₁ hC hnBern hmatch
  refine ⟨h.2,fun l hl => ?_⟩
  exact iid_shifted_binomial_local_excess_left hk μ hμ hm hl hb' hp₀ hC h.1

set_option maxHeartbeats 340000 in
theorem iid_fractional_deficit_ge_one_le {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ico (0 : ℝ) 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ)) :
    iidLowerTail (n+1) μ b ≤ binCDF (n+1) k (m-f/(n+1 : ℕ)) := by
  let d := n+1
  let a := (b+1)/(d : ℝ)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have ha₀ : 0 < a := div_pos (by rw [hb]; linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1]) hd
  have ha₁ : a ≤ m := (div_le_iff₀ hd).mpr (by linarith only [hδ])
  have hda : (d : ℝ)*a-b = 1 := by dsimp only [a]; rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel_left]
  let lo : I := ⟨a,ha₀.le,(ha₁.trans hm₁.le)⟩
  let hi : I := ⟨m,hm₀.le,hm₁.le⟩
  let F (t : I) := binCDF d k ((t : ℝ)-f/(d : ℝ))
  have hF : Continuous F := by unfold F binCDF; fun_prop
  have hlow : (k : ℝ) ≤ b := by rw [hb]; exact le_add_of_nonneg_right hf.1
  have hhigh : b < (k : ℝ)+1 := by rw [hb]; exact add_lt_add_right hf.2 _
  have H (t : I) (ht : t ∈ Icc lo hi) (htEx : F t < maximizingIIDValue d b t) :
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P),
        (∀ᵐ y ∂P, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂P) = t ∧
        iidLowerTail d P b = maximizingIIDValue d b t ∧
        IsMaximizingIID d b t P ∧ (¬ ∀ᵐ y ∂P, y ∈ ({0,1} : Set ℝ)) := by
    obtain ⟨ρ,hρ,hp⟩ := exists_realLaw_at_maximizingIIDValue d b t
    let P := toRealLaw ρ
    have hP := toRealLaw_support ρ
    have hPm : (∫ y, y ∂P) = t := congrArg Subtype.val hρ
    refine ⟨P,inferInstance,hP,hPm,hp,?_,?_⟩
    · intro ν _ hν hνm
      rw [show iidLowerTail d P b = maximizingIIDValue d b t from hp]
      exact iidLowerTail_le_maximizingIIDValue ν hν hνm
    · intro he
      have hBern := iidLowerTail_binomial_at_floor hk P he hPm hlow hhigh
      have ht₀ : 0 < (t : ℝ) := ha₀.trans_le ht.1
      have ht₁ : (t : ℝ) < 1 := (show (t : ℝ) ≤ m from ht.2).trans_lt hm₁
      have hdiff : 0 ≤ (t : ℝ)-f/(d : ℝ) := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ hd).mpr
        have h := mul_le_mul_of_nonneg_left (show a ≤ (t : ℝ) from ht.1) hd.le
        linarith only [h,hda,hb,Nat.cast_nonneg (α := ℝ) k]
      have horder : (t : ℝ)-f/(d : ℝ) ≤ t := sub_le_self _ (div_nonneg hf.1 hd.le)
      have hbin : binCDF d k t ≤ F t := (binCDF_strictAntiOn (show k < d by dsimp [d]; omega)).antitoneOn
        ⟨hdiff,horder.trans ht₁.le⟩ ⟨ht₀.le,ht₁.le⟩ horder
      exact htEx.not_ge (hp.symm.trans_le (hBern.trans_le hbin))
  have hbase : maximizingIIDValue d b lo ≤ F lo := by
    by_contra! h
    obtain ⟨P,hPp,hP,hmP,hp,hmax,hn⟩ := H lo ⟨le_rfl,ha₁⟩ h
    let := hPp
    have h' : F lo ≤ iidLowerTail d P b := h.le.trans_eq hp.symm
    exact (iid_fractional_envelope_step hk P hP hmP ha₀ (ha₁.trans_lt hm₁) hb hf
      hda.ge hfsmall hmax hn h').1 hda
  apply (iidLowerTail_le_maximizingIIDValue (m := hi) μ hμ hm).trans
  apply maximizingIIDValue_le_of_descending_excess ha₁ hF hbase
  intro t ht hEx
  obtain ⟨P,hPp,hP,hmP,hp,hmax,hn⟩ := H t ⟨ht.1.le,ht.2⟩ hEx
  let := hPp
  have ht₀ := ha₀.trans ht.1
  have ht₁ := (show (t : ℝ) ≤ m from ht.2).trans_lt hm₁
  have hδt : 1 ≤ (d : ℝ)*t-b := hda ▸
    sub_le_sub_right (mul_le_mul_of_nonneg_left (show a ≤ (t : ℝ) from ht.1.le) hd.le) b
  have h' : F t ≤ iidLowerTail d P b := hEx.le.trans_eq hp.symm
  obtain ⟨r,hr,ν,hνp,hν,hνm,hgain⟩ :=
    (iid_fractional_envelope_step hk P hP hmP ht₀ ht₁ hb hf hδt hfsmall hmax hn h').2 a ht.1
  let := hνp
  let r' : I := ⟨r,(ha₀.trans hr.1).le,(hr.2.trans ht₁).le⟩
  have hR := iidLowerTail_le_maximizingIIDValue (d := d) (b := b) (m := r') ν hν hνm
  rw [hp] at hgain
  exact ⟨r',⟨hr.1.le,hr.2⟩,hgain.trans_le (sub_le_sub_right hR (F r'))⟩

theorem iid_fractional_deficit_ge_one_strict {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ico (0 : ℝ) 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    iidLowerTail (n+1) μ b < binCDF (n+1) k (m-f/(n+1 : ℕ)) := by
  apply (iid_fractional_deficit_ge_one_le hk μ hμ hm hm₀ hm₁ hb hf hδ hfsmall).lt_of_ne
  intro he
  have hmax : IsMaximizingIID (n+1) b m μ := by
    intro ν _ hν hνm
    rw [he]
    exact iid_fractional_deficit_ge_one_le hk ν hν hνm hm₀ hm₁ hb hf hδ hfsmall
  have hstep := iid_fractional_envelope_step hk μ hμ hm hm₀ hm₁ hb hf hδ hfsmall hmax hnBern he.ge
  let d := n+1
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  let a := (b+1)/(d : ℝ)
  have ha₀ : 0 < a := div_pos (by rw [hb]; linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1]) hd
  have hδ' := hδ.lt_of_ne hstep.1.symm
  have ham : a < m := (div_lt_iff₀ hd).mpr (by linarith only [hδ'])
  obtain ⟨r,hr,ν,hνp,hν,hνm,hgain⟩ := hstep.2 a ham
  let := hνp
  have hδr : 1 ≤ (d : ℝ)*r-b := by
    have hh := (div_lt_iff₀ hd).mp hr.1
    linarith only [hh]
  have hbound := iid_fractional_deficit_ge_one_le hk ν hν hνm (ha₀.trans hr.1)
    (hr.2.trans hm₁) hb hf hδr hfsmall
  rw [he,sub_self] at hgain
  exact (sub_nonpos.mpr hbound).not_gt hgain

end Chord
