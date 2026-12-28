module

public import Chord.IIDIntegerSlope
public import Chord.IIDEnvelopeCompactness

@[expose] public section

/-! The binomial envelope at integer quotas with a deficit at least one.
A positive maximum advantage on the interval of means contradicts
the local downward improvement. -/

open Filter MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

private theorem iidInteger_binomial_of_bernoulli {n k : ℕ} (hk : k ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] (hP : ∀ᵐ y ∂P, y ∈ ({0,1} : Set ℝ)) {m : I}
    (hm : (∫ y, y ∂P) = m) : iidLowerTail (n+1) P k = binCDF (n+1) k m := by
  change (iidSumLaw (n+1) P).real (Iic (k : ℝ)) = _
  rw [iidSumLaw_eq_binomial (n+1) P m hP hm]
  exact lowerTail_binomial (by omega : k ≤ n+1) m le_rfl (lt_add_one _)

private theorem iidInteger_binomial_pos {n k : ℕ} (m : ℝ) (hm₀ : 0 < m) (hm₁ : m < 1) :
    0 < binCDF (n+1) k m := by
  unfold binCDF
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos k),by simpa using pow_pos (sub_pos.mpr hm₁) (n+1)⟩

theorem iidIntegerDeficitGeOne_le {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ x, x ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hdef : 1 ≤ ((n+1 : ℕ) : ℝ)*m-k) :
    iidLowerTail (n+1) μ k ≤ binCDF (n+1) k m := by
  let d := n+1
  let B (t : I) := binCDF d k t
  let E (t : I) := maximizingIIDValue d k t-B t
  let a : ℝ := (k+1 : ℕ)/(d : ℝ)
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have ha₀ : 0 < a := div_pos (by positivity) hd
  have ha₁ : a ≤ m := (div_le_iff₀ hd).mpr (by push_cast; linarith only [hdef])
  have hda : (d : ℝ)*a-(k : ℝ) = 1 := by
    dsimp only [a]
    rw [mul_div_cancel₀ _ hd.ne',Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  let am : I := ⟨a,ha₀.le,ha₁.trans hm₁.le⟩
  let bm : I := ⟨m,hm₀.le,hm₁.le⟩
  have hab : am ≤ bm := ha₁
  have hcont : Continuous B := by unfold B binCDF; fun_prop
  have hE : UpperSemicontinuous E := by
    simpa only [E, sub_eq_add_neg, Pi.neg_apply] using
      (upperSemicontinuous_maximizingIIDValue d k).add' hcont.neg.upperSemicontinuous
        (fun _ => continuous_add.continuousAt)
  by_contra! h
  have hEbm : 0 < E bm := sub_pos.mpr
    (h.trans_le (iidLowerTail_le_maximizingIIDValue (m := bm) μ hμ hm))
  have hInterval : (Icc am bm).Nonempty := ⟨bm, hab, le_rfl⟩
  obtain ⟨t,ht,htmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    hInterval (isClosed_Icc (a := am) (b := bm)).isCompact (hE.upperSemicontinuousOn (Icc am bm))
  have hEt : 0 < E t := hEbm.trans_le (htmax ⟨hab,le_rfl⟩)
  obtain ⟨ρ,hρ,hpt⟩ := exists_realLaw_at_maximizingIIDValue d k t
  let P := toRealLaw ρ
  have hp : iidLowerTail d P k = maximizingIIDValue d k t := hpt
  have hP := toRealLaw_support ρ
  have hPm : (∫ x, x ∂P) = t := congrArg Subtype.val hρ
  have ht₀ : 0 < (t : ℝ) := ha₀.trans_le ht.1
  have ht₁ : (t : ℝ) < 1 := (show (t : ℝ) ≤ m from ht.2).trans_lt hm₁
  have hcomp : binCDF d k t < iidLowerTail d P k := by rw [hp]; exact sub_pos.mp hEt
  have hatt : a < (t : ℝ) := by
    apply ht.1.lt_of_ne
    intro he
    have h := (iidIntegerDeficitOne hk P hP hPm ht₀ ht₁ (he ▸ hda)).1
    exact hcomp.not_ge h
  have hPmax : IsMaximizingIID d k t P := by
    intro ν _ hν hνm
    rw [hp]
    exact iidLowerTail_le_maximizingIIDValue (m := t) ν hν hνm
  have hnotB : ¬ ∀ᵐ x ∂P, x ∈ ({0,1} : Set ℝ) :=
    fun hB => hcomp.ne' (iidInteger_binomial_of_bernoulli hk P hB hPm)
  have hb₀ : (k : ℝ) < (d : ℝ)*t := by
    have hh := mul_lt_mul_of_pos_left hatt hd
    linarith only [hh,hda]
  have hp₀ := (iidInteger_binomial_pos (n := n) (k := k) (t : ℝ) ht₀ ht₁).trans hcomp
  let U : UnitLaw (t : ℝ) := ⟨P,inferInstance,hP,hPm⟩
  have hp₁ : iidLowerTail d P k < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := k) (by simpa using hb₀)
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  obtain ⟨r,hr,ν,hνp,hν,hνm,hr'⟩ := iid_integer_local_excess hk P hP hPm hatt ht₀ ht₁
    hb₀ hp₀ hp₁ hPmax hnotB hcomp.le
  let := hνp
  let r' : I := ⟨r,ha₀.le.trans hr.1.le,hr.2.le.trans ht₁.le⟩
  have hR : r' ∈ Icc am bm := ⟨hr.1.le,hr.2.le.trans (show (t : ℝ) ≤ m from ht.2)⟩
  have hbound := iidLowerTail_le_maximizingIIDValue (d := d) (b := (k : ℝ)) (m := r') ν hν hνm
  have h := hr'.trans_le (sub_le_sub_right hbound (binCDF d k r))
  rw [hp] at h
  exact h.not_ge (htmax hR)

theorem iidIntegerDeficitGeOne {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ x, x ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hdef : 1 ≤ ((n+1 : ℕ) : ℝ)*m-k) :
    iidLowerTail (n+1) μ k ≤ binCDF (n+1) k m ∧
      (iidLowerTail (n+1) μ k = binCDF (n+1) k m → ∀ᵐ x ∂μ, x ∈ ({0,1} : Set ℝ)) := by
  refine ⟨iidIntegerDeficitGeOne_le hk μ hμ hm hm₀ hm₁ hdef, fun he => ?_⟩
  rcases hdef.eq_or_lt with hd | hd
  · exact (iidIntegerDeficitOne hk μ hμ hm hm₀ hm₁ hd.symm).2 he
  by_contra hnot
  let d := n+1
  let a : ℝ := (k+1 : ℕ)/(d : ℝ)
  have hd₀ : 0 < (d : ℝ) := by dsimp [d]; positivity
  have ha₀ : 0 < a := div_pos (by positivity) hd₀
  have ha₁ : a < m := (div_lt_iff₀ hd₀).mpr (by push_cast; linarith only [hd])
  have hb : (k : ℝ) < (d : ℝ)*m := by linarith only [hd]
  have hp₀ : 0 < iidLowerTail d μ k := he.symm ▸ iidInteger_binomial_pos m hm₀ hm₁
  let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
  have hp₁ : iidLowerTail d μ k < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := k) (by simpa using hb)
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  have hmax : IsMaximizingIID d k m μ := by
    intro ν _ hν hνm
    rw [he]
    exact iidIntegerDeficitGeOne_le hk ν hν hνm hm₀ hm₁ hdef
  obtain ⟨r,hr,ν,hνp,hν,hνm,h'⟩ := iid_integer_local_excess hk μ hμ hm ha₁ hm₀ hm₁
    hb hp₀ hp₁ hmax hnot he.ge
  let := hνp
  have hR : 1 ≤ (d : ℝ)*r-k := by
    have ha := (div_lt_iff₀ hd₀).mp hr.1
    push_cast at ha
    linarith only [ha]
  have hB := iidIntegerDeficitGeOne_le hk ν hν hνm (ha₀.trans hr.1) (hr.2.trans hm₁) hR
  rw [he,sub_self] at h'
  exact (sub_nonpos.mpr hB).not_gt h'

end Chord
