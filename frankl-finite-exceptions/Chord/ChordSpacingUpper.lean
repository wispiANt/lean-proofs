module

public import Chord.RankSpacingIntegral
public import Chord.ChordRankGeometry

@[expose] public section

/-! The upper bound 11/10 on the spacing in the branch c ≥ 1
of the finite chord geometry. -/

open Set MeasureTheory

namespace Chord

theorem binQuantile_adjacent_spacing_lt_of_large_deficit {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {f p : ℝ} (hf : f ∈ Ico 0 1) (hp : p ∈ Ioo 0 1)
    (hspace : 1 ≤ binQuantile (show k+1 < n+1 by omega) p -
      binQuantile (show k < n+1 by omega) p)
    (hδ₀ : 2/3 < binomialChord hk f p-((k : ℝ)+f))
    (hδ₁ : binomialChord hk f p-((k : ℝ)+f) ≤ 1) :
    binQuantile (show k+1 < n+1 by omega) p -
      binQuantile (show k < n+1 by omega) p < 11/10 := by
  let d := n+1
  let j := k+1
  let m := d-j
  let u := binQuantile (show k < d by dsimp [d]; omega) p
  let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
  let c := v-u
  let q := (j : ℝ)-u
  have hu := binQuantile_spec (show k < d by dsimp [d]; omega) hp
  have hv := binQuantile_spec (show k+1 < d by dsimp [d]; omega) hp
  change u ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (u/(d : ℝ)) = p at hu
  change v ∈ Ioo 0 (d : ℝ) ∧ binCDF d (k+1) (v/(d : ℝ)) = p at hv
  have ⟨hlo,hhi,hD⟩ := chord_deficit_range_of_slope_ge_one hk hf hp hspace hδ₀ hδ₁
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hm : 2*j+1 ≤ m := by dsimp [j,m,d]; omega
  have hd : j+m = d := Nat.add_sub_of_le (by dsimp [j,d]; omega)
  have hj₀ : 0 < j := by omega
  have hm₀ : 0 < m := by omega
  have hq : q ∈ Icc (0 : ℝ) (1/3) := by
    change 2/3 < u-k at hlo
    change u-k ≤ 1 at hhi
    dsimp only [q,j]
    push_cast
    exact ⟨by linarith only [hhi],by linarith only [hlo]⟩
  have hqu : q < (j : ℝ) := sub_lt_self _ hu.1.1
  have hQ : (j : ℝ)-q = u := by unfold q; ring
  have hV : u+c = v := by unfold c; ring
  have hfCDF := binCDF_adjacent_rank_gap_at hj₀ hm₀ hq.1 hqu c
  dsimp only at hfCDF
  rw [hd,hQ,hV,show j-1=k by simp [j]] at hfCDF
  rw [hu.2,hv.2,sub_self] at hfCDF
  have hqDen : 0 < ((m : ℝ)+q) := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hm₀) hq.1
  have hL : 0 < binomialSlope (d-1) j (u/(d : ℝ)) := by
    have hD₀ : 0 < (d : ℝ) := hu.1.1.trans hu.1.2
    have huD := div_pos hu.1.1 hD₀
    have huD' := sub_pos.mpr ((div_lt_one hD₀).mpr hu.1.2)
    unfold binomialSlope
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [j,d]; omega))) (pow_pos huD _))
      (pow_pos huD' _)
  have hI : (∫ s in (0 : ℝ)..c, rankIntegrand j m q s) = 1+q/(m : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfCDF.symm).resolve_left hL.ne')
  change c < (11/10 : ℝ)
  by_contra! h
  have hcv : c < (m : ℝ)+q := by
    have hDm : (j : ℝ)+(m : ℝ) = d := by exact_mod_cast hd
    unfold c q
    linarith only [hv.1.2,hDm]
  have hInt : (∫ s in (0 : ℝ)..(11/10), rankIntegrand j m q s) ≤
      ∫ s in (0 : ℝ)..c, rankIntegrand j m q s := by
    have hcont : Continuous (rankIntegrand j m q) := by unfold rankIntegrand; fun_prop
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) h _ (hcont.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) c) measurableSet_Ioc] with t ht
    have hp : 0 ≤ 1+t/((j : ℝ)-q) := by rw [hQ]; exact add_nonneg zero_le_one (div_nonneg ht.1.le hu.1.1.le)
    have hqT : 0 ≤ 1-t/((m : ℝ)+q) := sub_nonneg.mpr ((div_le_one hqDen).mpr (ht.2.trans hcv.le))
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg hqT _)
  exact ((integral_rank_spacing_lt_at_eleven_tenths hj hm hq).trans_le hInt).not_ge hI.le

end Chord
