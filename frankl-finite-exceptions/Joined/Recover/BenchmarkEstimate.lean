module

public import Joined.Recover.RankBenchmark

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Quantitative form of the lower bound in (10.3), for an arbitrary
truncation length and an upper bound on the normalized slope. -/
theorem benchmark_truncated (a : Parameters) (J S : ℕ) {M v A η L₀ : ℝ}
    (hm : width a J ≤ a.n) (hJ : J ≤ a.d) (hd : a.d ≤ a.n) (hM : 0 < M)
    (hK : M ≤ J) (hmJ : M ≤ (width a J : ℝ)-J)
    (hg : M ≤ (Split.pure a J).g) (hN : M ≤ ((Split.pure a J).N : ℝ)-(Split.pure a J).g)
    (hS : (S : ℝ)+1 ≤ M/2) (hv : 0 < v)
    (hSlope : v ≤ centeredRankSlope (Split.pure a J))
    (hL : centeredRankSlope (Split.pure a J) ≤ L₀*v)
    (hA : 0 ≤ A) (hAS : A ≤ v*((S : ℝ)+1))
    (hη : 8*((S : ℝ)+1)^2/M ≤ η) :
    pureAtom a J*Real.exp (-η)*(1-Real.exp (-A))/(L₀*v) ≤ (block a J).card := by
  let L := centeredRankSlope (Split.pure a J)
  let q := Real.exp (-L)
  let E := 8*((S : ℝ)+1)^2/M
  have hLp : 0 < L := hv.trans_le hSlope
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLp)
  have hDen : 1-q ≤ L := by
    have h := Real.add_one_le_exp (-L)
    change -L+1 ≤ q at h
    linarith only [h]
  have hPow : q^(S+1) ≤ Real.exp (-A) := by
    unfold q
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := mul_le_mul_of_nonneg_right hSlope (show 0 ≤ (S : ℝ)+1 by positivity)
    nlinarith only [hh,hAS]
  have hDom : (1-Real.exp (-A))/(L₀*v) ≤ (1-q^(S+1))/(1-q) := by
    have he : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)
    have hp : 0 < 1-q := sub_pos.mpr hq
    rw [div_le_div_iff₀ (hLp.trans_le hL) hp]
    exact mul_le_mul (show 1-Real.exp (-A) ≤ 1-q^(S+1) by linarith only [hPow])
      (hDen.trans hL) hp.le (sub_nonneg.mpr (hPow.trans he))
  have hE : Real.exp (-η) ≤ Real.exp (-E) :=
    Real.exp_le_exp.mpr (neg_le_neg hη)
  have hG : 0 ≤ (1-Real.exp (-A))/(L₀*v) := by
    apply div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)))
    exact (hLp.trans_le hL).le
  have h := rank_benchmark_sum a J S hm hJ hd hM hK hmJ hg hN hS hLp
  change pureAtom a J*Real.exp (-E)*((1-q^(S+1))/(1-q)) ≤ _ at h
  have hc : 0 ≤ pureAtom a J := by simp [pureAtom]; positivity
  have hh := mul_le_mul hE hDom hG (Real.exp_pos (-E)).le
  rw [mul_div_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh hc).trans (by simpa only [mul_assoc] using h)

end Window.Recover
