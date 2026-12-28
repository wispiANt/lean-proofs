module

public import Chord.RankShortIntegral
public import Chord.ChordIIDPersistence
public import Chord.ChordRankGeometry

@[expose] public section

/-! The 91/100 lower bound for the short adjacent-quantile spacing. -/

open Set

namespace Chord

theorem binQuantile_adjacent_spacing_gt_of_short_spacing {n k : ℕ} (hd : 7 ≤ n+1)
    (hk₀ : 0 < k) (hk : k < n) {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    f*(1+1/(d : ℝ)) > 2*x/(d : ℝ) → c < 1 → x-((k : ℝ)+f) = 1 → 91/100 < c := by
  intro d u v c x hlarge hc hδ
  let j := k+1
  let m := d-j
  let q := (j : ℝ)-u
  have hj₀ : 0 < j := by dsimp [j]; omega
  have hjd : j < d := by dsimp [j,d]; omega
  have hd' : j+m = d := Nat.add_sub_of_le hjd.le
  have hd₀ : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hu := binQuantile_spec (show k < d by dsimp [d]; omega) hp
  have hv := binQuantile_spec (show k+1 < d by dsimp [d]; omega) hp
  change u ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (u/(d : ℝ)) = p at hu
  change v ∈ Ioo 0 (d : ℝ) ∧ binCDF d (k+1) (v/(d : ℝ)) = p at hv
  have hc₀ : 0 < c := by
    have hh := binQuantile_lt_next hk hp
    exact sub_pos.mpr hh
  have hx : x = (k : ℝ)+f+1 := by linarith only [hδ]
  have hdim : 2*k+4 ≤ d := by
    have he := (div_lt_iff₀ hd₀).mp hlarge
    rw [hx,mul_assoc,add_mul,one_mul,one_div,inv_mul_cancel₀ hd₀.ne'] at he
    have hF : f*((d : ℝ)-1) < (d : ℝ)-1 :=
      mul_lt_of_lt_one_left (by
        have : (7 : ℝ) ≤ d := by exact_mod_cast hd
        linarith only [this]) hf.2
    have hh : ((2*k+3 : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith only [he,hF]
    have hn := (Nat.cast_lt (α := ℝ)).mp hh
    omega
  have hm : 5 ≤ m := by dsimp [m,j,d] at *; omega
  have hm₀ : 0 < m := by omega
  have hq : q ∈ Icc (-(1-c)) 0 := by
    have hxu : x = u+f*c := by dsimp [x,c]; ring
    have he : q = -f*(1-c) := by dsimp [q,j]; push_cast; linarith only [hxu,hx]
    rw [he]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hf.2.le) (sub_nonneg.mpr hc.le)],
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.1.le) (sub_nonneg.mpr hc.le)⟩
  have hQ : (j : ℝ)-q = u := by unfold q; ring
  have hV : u+c = v := by unfold c; ring
  have hM : 0 < (m : ℝ)+q := by
    have h₁ : (5 : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h₁,hq.1,hc₀]
  have hqn : q < (j : ℝ) := sub_lt_self _ hu.1.1
  have hfCDF := binCDF_adjacent_rank_gap_at_of_positive_denominators hj₀ hm₀ hM hqn c
  dsimp only at hfCDF
  rw [hd',hQ,hV,show j-1=k by simp [j],hu.2,hv.2,sub_self] at hfCDF
  have hL : 0 < binomialSlope (d-1) j (u/(d : ℝ)) := by
    have huD := div_pos hu.1.1 hd₀
    have huD' := sub_pos.mpr ((div_lt_one hd₀).mpr hu.1.2)
    unfold binomialSlope
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos huD _))
      (pow_pos huD' _)
  have hI : (∫ s in (0 : ℝ)..c, rankIntegrand j m q s) = 1+q/(m : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfCDF.symm).resolve_left hL.ne')
  exact short_rank_integral_not_eq hj₀ hm ⟨hc₀,hc⟩ hq hI

end Chord
