module

public import Joined.Tree.CompletedNodeLaw
public import Joined.Tree.GroupedDepth
public import Joined.Tree.MergerMomentBudget

@[expose] public section

open Finset Window WindowMerge

namespace WindowTree

/-- The higher centered norm is one of the two nonnegative terms
in the risk of the actual completed law. -/
theorem completed_risk_controls_norm {m N n : ℕ} (A : CompletedOrderData m N n)
    (b : ℕ) (cap : AdjacentRankCap) (c h : ℝ) :
    c*(A.cappedVariance b cap h ^ (1/h : ℝ))^2 ≤ A.risk b cap c h := by
  have hv (p : ℝ) : 0 ≤ A.cappedVariance b cap p := by
    unfold CompletedOrderData.cappedVariance
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr cap.normalized.2)
      (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg cap.normalized.1 (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  exact le_add_of_nonneg_left (hv _)

/-- The §24.2 mean error becomes a summable per-row charge when
the two child laws obey the actual grouped-depth moment bounds. -/
theorem completed_mean_charge_of_depth {m N n : ℕ} (A : CompletedOrderData m N n)
    (l r : MergeShape) (cap₁ cap₂ : AdjacentRankCap) (c h C base charge : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 < A.K) (hb : 0 ≤ base) (hcharge : 0 ≤ charge)
    (hl : 0 < l.rows) (hr : 0 < r.rows)
    (hLd : 2^l.height ≤ 2*l.rows) (hRd : 2^r.height ≤ 2*r.rows)
    (hLm : A.risk l.rows cap₁ c h ≤ ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows)
    (hRm : A.risk r.rows cap₂ c h ≤ ((base+2*charge)*(3/2 : ℝ)^r.height-2*charge)*r.rows) :
    let s₁ := A.cappedVariance l.rows cap₁ h ^ (1/h : ℝ)
    let s₂ := A.cappedVariance r.rows cap₂ h ^ (1/h : ℝ)
    let b := ((l.rows+r.rows : ℕ) : ℝ)
    C*s₁*s₂/(b*A.K) ≤
      (C*(2*(base+2*charge))/c/A.K)*b^(-83/200 : ℝ)*b := by
  intro s₁ s₂ b
  let D := 2*(base+2*charge)
  have hb₀ : 0 < b := Nat.cast_pos.mpr (Nat.add_pos_left hl r.rows)
  have hK' : (0 : ℝ) < A.K := Nat.cast_pos.mpr hK
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hf (t : MergeShape) (hq : t.rows ≤ l.rows+r.rows) :
      D*(t.rows : ℝ)^(317/200 : ℝ) ≤ D*b^(317/200 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hq) (by norm_num)) hD
  have hL := hLm.trans (completed_depth_moment_bound l hl hLd base charge hb hcharge)
  have hR := hRm.trans (completed_depth_moment_bound r hr hRd base charge hb hcharge)
  have hs := add_le_add (hL.trans (hf l (Nat.le_add_right ..)))
    (hR.trans (hf r (Nat.le_add_left ..)))
  have h := completed_merger_per_row_mean b A.K c C D 1 s₁ s₂
    (A.risk l.rows cap₁ c h) (A.risk r.rows cap₂ c h) hb₀ hK' hc hC (completed_risk_controls_norm A _ _ c h)
    (completed_risk_controls_norm A _ _ c h)
    (by simp only [one_pow,mul_one,two_mul,add_mul]; exact hs)
  apply (div_le_iff₀ hb₀).mp
  simpa only [D,one_pow,mul_one,mul_one_div] using h

end WindowTree
