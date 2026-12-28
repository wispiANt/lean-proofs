module

public import Chord.StarLocalPersistence
public import Chord.IIDIntegerEnvelope
public import Chord.ChordEnvelopePersistence
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-! The star excess propagates to larger total means. At an integer
quota, the bound at unit deficit closes the lower-deficit interval. -/

open Filter MeasureTheory Set unitInterval
open scoped Topology

namespace Chord

theorem continuous_quotaStar (d i : ℕ) : Continuous (quotaStar d i) := by
  unfold quotaStar
  refine Continuous.finset_sup'_apply _ (fun k _ => ?_)
  unfold binCDF
  fun_prop

private theorem fromStar_integer_pos {n k : ℕ} {δ : ℝ} (_hδ : 0 < δ) (hd : δ < (n+1 : ℕ)) :
    0 < quotaStar (n+1) k δ := by
  have h := le_quotaStar (d := n+1) (Nat.zero_le k) δ
  have hp : 0 < 1-δ/(n+1 : ℕ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd)
  have h0 : 0 < binCDF (n+1) 0 ((((0 : ℕ) : ℝ)+δ)/(n+1 : ℕ)) := by
    simpa [binCDF] using pow_pos hp (n+1)
  exact h0.trans_le h

private theorem iid_integer_star_step {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m m' : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hm' : m < m')
    (hδ₀ : 0 < (n+1 : ℕ)*m-k) (hδ₁ : (n+1 : ℕ)*m-k ≤ 1)
    (hmax : IsMaximizingIID (n+1) k m μ)
    (hn : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hle : quotaStar (n+1) k ((n+1 : ℕ)*m-k) ≤ iidLowerTail (n+1) μ k) :
    ∃ r ∈ Ioo m m', ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂ν) = r ∧
      iidLowerTail (n+1) μ k-quotaStar (n+1) k ((n+1 : ℕ)*m-k) <
        iidLowerTail (n+1) ν k-quotaStar (n+1) k ((n+1 : ℕ)*r-k) := by
  let d := n+1
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hb := sub_pos.mp hδ₀
  have hdδ : (d : ℝ)*m-k < (d : ℝ) := by
    have h := mul_lt_mul_of_pos_left hm₁ hd
    linarith only [h,Nat.cast_nonneg (α := ℝ) k]
  have hp₀ := (fromStar_integer_pos hδ₀ hdδ).trans_le hle
  let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
  have hp₁ : iidLowerTail d μ k < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := k) (by simpa [d] using hb)
    simpa only [independentLowerTail,iidLowerTail_eq] using h
  obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  have hstep := iid_star_eventually_persists_right hk μ hμ hm hm₀ hm₁ le_rfl hb hp₀ hp₁ hδ₁ hC hn hle
  have hh : 0 < (d : ℝ)*(m'-m) := mul_pos hd (sub_pos.mpr hm')
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ((d : ℝ)*(m'-m)) := Ioo_mem_nhdsGT hh
  obtain ⟨t,ht,⟨ν,hν,hνS,hνm,hgain⟩⟩ := (hnear.and hstep).exists
  have ht' : t/(d : ℝ) < m'-m := (div_lt_iff₀ hd).mpr (by simpa [mul_comm] using ht.2)
  refine ⟨m+t/(d : ℝ),⟨lt_add_of_pos_right _ (div_pos ht.1 hd), by linarith only [ht']⟩,
    ν,hν,hνS,hνm,?_⟩
  have he : (d : ℝ)*(m+t/(d : ℝ))-k = (d : ℝ)*m-k+t := by
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    ring
  rw [he]
  exact hgain

set_option maxHeartbeats 310000 in
theorem iidIntegerDeficitLtOne_le_star {n k : ℕ} (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hδ₀ : 0 < (n+1 : ℕ)*m-k) (hδ₁ : (n+1 : ℕ)*m-k < 1) :
    iidLowerTail (n+1) μ k ≤ quotaStar (n+1) k ((n+1 : ℕ)*m-k) := by
  let d := n+1
  let b : ℝ := (k+1 : ℕ)/(d : ℝ)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hb₀ : m < b := (lt_div_iff₀ hd).mpr (by push_cast; linarith only [hδ₁])
  have hb₁ : b < 1 := (div_lt_one hd).mpr (Nat.cast_lt.mpr (by dsimp [d]; omega))
  have hbd : (d : ℝ)*b-k = 1 := by
    dsimp only [b]
    rw [mul_div_cancel₀ _ hd.ne',Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  let lo : I := ⟨m,hm₀.le,hm₁.le⟩
  let hi : I := ⟨b,(hm₀.trans hb₀).le,hb₁.le⟩
  let S (r : I) := quotaStar d k ((d : ℝ)*(r : ℝ)-k)
  let E (r : I) := maximizingIIDValue d k r-S r
  have hSc : Continuous S :=
    (continuous_quotaStar d k).comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hE : UpperSemicontinuous E := by
    simpa only [E,sub_eq_add_neg,Pi.neg_apply] using
      (upperSemicontinuous_maximizingIIDValue d k).add' hSc.neg.upperSemicontinuous
        (fun _ => continuous_add.continuousAt)
  by_contra! hx
  have hElo : 0 < E lo := sub_pos.mpr
    (hx.trans_le (iidLowerTail_le_maximizingIIDValue (m := lo) μ hμ hm))
  have hI : (Icc lo hi).Nonempty := ⟨lo,le_rfl,hb₀.le⟩
  obtain ⟨t,ht,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hI isCompact_Icc
    (hE.upperSemicontinuousOn (Icc lo hi))
  obtain ⟨ρ,hρ,hpt⟩ := exists_realLaw_at_maximizingIIDValue d k t
  let P := toRealLaw ρ
  have hp : iidLowerTail d P k = maximizingIIDValue d k t := hpt
  have hP := toRealLaw_support ρ
  have hPm : (∫ y, y ∂P) = t := congrArg Subtype.val hρ
  have ht₀ : 0 < (t : ℝ) := hm₀.trans_le ht.1
  have ht₁ : (t : ℝ) < 1 := (show (t : ℝ) ≤ b from ht.2).trans_lt hb₁
  have hEt : 0 < E t := hElo.trans_le (hmax ⟨le_rfl,hb₀.le⟩)
  have hEx : S t < iidLowerTail d P k := hp.symm ▸ sub_pos.mp hEt
  have hS : binCDF d k t ≤ S t := by
    have h := le_quotaStar (d := d) (k := k) le_rfl ((d : ℝ)*t-k)
    rw [show ((k : ℝ)+((d : ℝ)*t-k))/(d : ℝ) = t by
      rw [add_sub_cancel, mul_div_cancel_left₀ _ hd.ne']] at h
    exact h
  have htb : (t : ℝ) < b := by
    apply (show (t : ℝ) ≤ b from ht.2).lt_of_ne
    intro he
    have hdef : (d : ℝ)*t-k = 1 := by rwa [he]
    exact hEx.not_ge (((iidIntegerDeficitOne hk.le P hP hPm ht₀ ht₁ hdef).1).trans hS)
  have hn : ¬ ∀ᵐ y ∂P, y ∈ ({0,1} : Set ℝ) := by
    intro he
    have hB : iidLowerTail d P k = binCDF d k t := by
      change (iidSumLaw d P).real (Iic (k : ℝ)) = _
      rw [iidSumLaw_eq_binomial d P t he hPm]
      exact lowerTail_binomial (by dsimp [d]; omega) t le_rfl (lt_add_one _)
    exact hEx.not_ge (hB.trans_le hS)
  have hPmax : IsMaximizingIID d k t P := by
    intro ν _ hν hνm
    rw [hp]
    exact iidLowerTail_le_maximizingIIDValue (m := t) ν hν hνm
  have hδt : 0 < (d : ℝ)*t-k := hδ₀.trans_le
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (show m ≤ (t : ℝ) from ht.1) hd.le) _)
  have hδt' : (d : ℝ)*t-k ≤ 1 := hbd ▸
    sub_le_sub_right (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ b from ht.2) hd.le) _
  obtain ⟨r,hr,ν,hνp,hν,hνm,hgain⟩ := iid_integer_star_step hk.le P hP hPm ht₀ ht₁ htb
    hδt hδt' hPmax hn hEx.le
  let := hνp
  let r' : I := ⟨r,(ht₀.trans hr.1).le,((hr.2.trans hb₁)).le⟩
  have hR : r' ∈ Icc lo hi := ⟨(show m ≤ (t : ℝ) from ht.1).trans hr.1.le,hr.2.le⟩
  have hgain' : E t < E r' := by
    have hbnd := iidLowerTail_le_maximizingIIDValue (d := d) (b := (k : ℝ)) (m := r') ν hν hνm
    rw [hp] at hgain
    exact hgain.trans_le (sub_le_sub_right hbnd (S r'))
  exact hgain'.not_ge (hmax hR)

theorem iidIntegerDeficitLtOne_star {n k : ℕ} (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hδ₀ : 0 < (n+1 : ℕ)*m-k) (hδ₁ : (n+1 : ℕ)*m-k < 1) :
    iidLowerTail (n+1) μ k ≤ quotaStar (n+1) k ((n+1 : ℕ)*m-k) ∧
      (iidLowerTail (n+1) μ k = quotaStar (n+1) k ((n+1 : ℕ)*m-k) →
        ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) := by
  refine ⟨iidIntegerDeficitLtOne_le_star hk μ hμ hm hm₀ hm₁ hδ₀ hδ₁,fun he => ?_⟩
  by_contra hn
  let d := n+1
  let b : ℝ := (k+1 : ℕ)/(d : ℝ)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hb₀ : m < b := (lt_div_iff₀ hd).mpr (by push_cast; linarith only [hδ₁])
  have hb₁ : b < 1 := (div_lt_one hd).mpr (Nat.cast_lt.mpr (by dsimp [d]; omega))
  have hmax : IsMaximizingIID d k m μ := by
    intro ν _ hν hνm
    rw [he]
    exact iidIntegerDeficitLtOne_le_star hk ν hν hνm hm₀ hm₁ hδ₀ hδ₁
  obtain ⟨r,hr,ν,hνp,hν,hνm,hgain⟩ := iid_integer_star_step hk.le μ hμ hm hm₀ hm₁ hb₀
    hδ₀ hδ₁.le hmax hn he.ge
  let := hνp
  have hδr : 0 < (d : ℝ)*r-k := hδ₀.trans_le
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hr.1.le hd.le) _)
  have hδr' : (d : ℝ)*r-k < 1 := by
    have h := (lt_div_iff₀ hd).mp hr.2
    push_cast at h
    linarith only [h]
  have hweak := iidIntegerDeficitLtOne_le_star hk ν hν hνm (hm₀.trans hr.1)
    (hr.2.trans hb₁) hδr hδr'
  rw [he,sub_self] at hgain
  exact (sub_nonpos.mpr hweak).not_gt hgain

end Chord
