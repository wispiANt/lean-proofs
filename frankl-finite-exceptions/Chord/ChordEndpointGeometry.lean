module

public import Chord.ChordLevel
public import Chord.BinomialMedian
public import Chord.ExtremalScaling
public import Chord.IIDShiftedEnvelopeCompactness

@[expose] public section

/-! Geometric facts for the downward chord argument from the unit
deficit endpoint. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

theorem binQuantile_first_gt_rank_at_unit_deficit {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hX : closedBinomialChord hk f p = (k : ℝ)+f+1) :
    (k : ℝ) < binQuantile (show k < n+1 by omega) p := by
  let d := n+1
  have hkd : k < d := by dsimp [d]; omega
  have hjd : k+1 < d := by dsimp [d]; omega
  let u := binQuantile hkd p
  let v := binQuantile hjd p
  have hu := binQuantile_spec hkd hp
  have hv := binQuantile_spec hjd hp
  change u ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (u/(d : ℝ)) = p at hu
  change v ∈ Ioo 0 (d : ℝ) ∧ binCDF d (k+1) (v/(d : ℝ)) = p at hv
  rw [closedBinomialChord_eq hk f hp] at hX
  change (1-f)*u+f*v = (k : ℝ)+f+1 at hX
  change (k : ℝ) < u
  by_contra! huk
  have hvk : ((k+2 : ℕ) : ℝ) < v := by
    by_contra! hh
    have hleft := mul_le_mul_of_nonneg_left huk (sub_nonneg.mpr hf.2.le)
    have hright := mul_le_mul_of_nonneg_left hh hf.1.le
    push_cast at hright
    nlinarith only [hleft,hright,hX,hf.2]
  have hkn : k+2 ≤ n := by
    have h := Nat.cast_lt.mp (hvk.trans hv.1.2)
    dsimp only [d] at h
    omega
  have h₀ := (binCDF_total_strictAntiOn hkd).antitoneOn (Ioo_subset_Icc_self hu.1)
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hkd.le⟩ huk
  rw [hu.2] at h₀
  have h₁ := (binCDF_total_strictAntiOn hjd).antitoneOn
    ⟨Nat.cast_nonneg _,(hvk.trans hv.1.2).le⟩ (Ioo_subset_Icc_self hv.1) hvk.le
  rw [hv.2] at h₁
  have hl := binCDF_at_integer_mean_gt_half hk₀ hk.le
  have hr := binCDF_at_integer_mean_lt_half (show 0 < k+2 by omega) hkn
  rw [show k+2-1 = k+1 by omega] at hr
  exact (hl.trans_le h₀).not_ge (h₁.trans hr.le)

theorem closedBinomialChord_gt_total_of_bernoulli {n k : ℕ} (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    {m : I} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    {b f : ℝ} (hb : b = k+f) (hf : f ∈ Ioo 0 1) :
    ((n+1 : ℕ) : ℝ)*(m : ℝ) < closedBinomialChord hk f (iidLowerTail (n+1) μ b) := by
  let d := n+1
  let x := (d : ℝ)*(m : ℝ)
  let p := iidLowerTail d μ b
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hx : x ∈ Ioo 0 (d : ℝ) := ⟨mul_pos hd hm₀,by
    have h := mul_lt_mul_of_pos_left hm₁ hd
    simpa [x] using h⟩
  have hp : p = binCDF d k m := iidLowerTail_binomial_at_floor hk.le μ hμ hm
    (by rw [hb]; exact le_add_of_nonneg_right hf.1.le)
    (by rw [hb]; exact add_lt_add_right hf.2 _)
  have hxM : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd.ne'
  have hkd : k < d := by dsimp [d]; omega
  have hjd : k+1 < d := by dsimp [d]; omega
  have hR : p ∈ Ioo 0 1 := by
    rw [hp]
    constructor
    · unfold binCDF
      exact Finset.sum_pos' (fun j _ => by positivity)
        ⟨0,Finset.mem_range.mpr (Nat.succ_pos k),by simpa using pow_pos (sub_pos.mpr hm₁) d⟩
    · have h := binCDF_strictAntiOn hkd
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) m.2 hm₀
      simpa only [binCDF_at_zero] using h
  have hu : binQuantile hkd p = x := by
    apply (binCDF_total_strictAntiOn hkd).injOn (Ioo_subset_Icc_self (binQuantile_spec hkd hR).1)
      (Ioo_subset_Icc_self hx)
    dsimp only
    rw [(binQuantile_spec hkd hR).2,hxM,hp]
  have hv : x < binQuantile hjd p := hu ▸ binQuantile_lt_next hk hR
  change x < closedBinomialChord hk f p
  rw [closedBinomialChord_eq hk f hR]
  change x < (1-f)*binQuantile hkd p+f*binQuantile hjd p
  rw [hu]
  nlinarith only [mul_pos hf.1 (sub_pos.mpr hv)]

theorem maximalQuotaTail_antitone {d : ℕ} (hd : 0 < d) (b : ℝ) :
    AntitoneOn (maximalQuotaTail d b) (Icc (0 : ℝ) (d : ℝ)) := by
  intro x hx y hy hxy
  let m (t : ℝ) := Set.projIcc 0 1 zero_le_one (t/(d : ℝ))
  have hm : m x ≤ m y := (monotone_projIcc zero_le_one)
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd)).mpr hxy)
  obtain ⟨μ,hμp,hμ,hμm,hmax⟩ := exists_maximizingIID d b (m x) (m x).2
  let := hμp
  obtain ⟨ν,hνp,hν,hνm,hνmax⟩ := exists_maximizingIID d b (m y) (m y).2
  let := hνp
  have hMx : iidLowerTail d μ b = maximizingIIDValue d b (m x) :=
    le_antisymm (iidLowerTail_le_maximizingIIDValue μ hμ hμm) (by
      obtain ⟨ρ,hρ,hpt⟩ := exists_realLaw_at_maximizingIIDValue d b (m x)
      rw [← hpt]
      exact hmax _ (toRealLaw_support ρ) (congrArg Subtype.val hρ))
  have hMy : iidLowerTail d ν b = maximizingIIDValue d b (m y) :=
    le_antisymm (iidLowerTail_le_maximizingIIDValue ν hν hνm) (by
      obtain ⟨ρ,hρ,hpt⟩ := exists_realLaw_at_maximizingIIDValue d b (m y)
      rw [← hpt]
      exact hνmax _ (toRealLaw_support ρ) (congrArg Subtype.val hρ))
  have h := maximizingIID_antitone_mean (m x).2.1 (show (m x : ℝ) ≤ m y from hm) μ ν hν hνm hmax
  rw [hMx,hMy] at h
  exact h

end Chord
