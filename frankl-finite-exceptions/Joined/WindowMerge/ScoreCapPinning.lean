module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Matching the means controls the two-sided error once the lower
deficit has small probability and bounded second moment. -/
theorem cap_pin_mean_L1 {Ω : Type*} [Fintype Ω] (w J V : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (s δ B μ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hmean : (∑ x, w x*(J x-V x)) ≤ μ)
    (htail : (∑ x, if s < V x-J x then w x else 0) ≤ δ)
    (hsecond : (∑ x, w x*(V x-J x)^2) ≤ B) :
    (∑ x, w x*|J x-V x|) ≤ μ+2*s+2*Real.sqrt (δ*B) := by
  let F (x : Ω) := if s < V x-J x then Real.sqrt (w x) else 0
  let G (x : Ω) := Real.sqrt (w x)*|V x-J x|
  have hF : (∑ x, (F x)^2) ≤ δ := by
    simpa only [F,ite_pow,zero_pow two_ne_zero,Real.sq_sqrt (hw _)] using htail
  have hG : (∑ x, (G x)^2) ≤ B := by
    simpa only [G,mul_pow,Real.sq_sqrt (hw _),sq_abs] using hsecond
  have hh := (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F G).trans
    (mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul hδ B] at hh
  have hp (x : Ω) : w x*max (V x-J x) 0 ≤ s*w x+F x*G x := by
    by_cases h : s < V x-J x
    · have h₀ : 0 ≤ V x-J x := hs.trans h.le
      dsimp only [F,G]
      rw [ite_eq_left h,abs_of_nonneg h₀,← mul_assoc,← sq,Real.sq_sqrt (hw x),max_eq_left h₀]
      exact le_add_of_nonneg_left (mul_nonneg hs (hw x))
    · dsimp only [F]
      rw [ite_eq_right h,zero_mul,add_zero,mul_comm s]
      exact mul_le_mul_of_nonneg_left (max_le (le_of_not_gt h) hs) (hw x)
  have hpos : (∑ x, w x*max (V x-J x) 0) ≤ s+Real.sqrt (δ*B) := by
    refine (Finset.sum_le_sum fun x _ => hp x).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hn,mul_one]
    exact add_le_add_right hh s
  have hx (x : Ω) : |J x-V x| = (J x-V x)+2*max (V x-J x) 0 := by
    by_cases hz : 0 ≤ J x-V x
    · rw [abs_of_nonneg hz,max_eq_right (by linarith),mul_zero,add_zero]
    · rw [abs_of_neg (lt_of_not_ge hz),max_eq_left (by linarith)]
      ring
  simp only [hx,mul_add,Finset.sum_add_distrib]
  have he : (∑ x, w x*(2*max (V x-J x) 0)) = 2*(∑ x, w x*max (V x-J x) 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he]
  linarith only [hmean,hpos]

/-- Truncating the h-th moment at a fixed radius reduces the bounded
part to the L¹ estimate from mean pinning. -/
theorem score_cap_power_from_l1 {Ω : Type*} [Fintype Ω] (w J V : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (R p : ℝ) (hR : 0 < R) (hp : 1 ≤ p) :
    (∑ x, w x*|J x-V x|^p) ≤ (2*R)^(p-1)*(∑ x, w x*|J x-V x|) +
      (2:ℝ)^p*((∑ x, if R < |J x| then w x*|J x|^p else 0) +
        (∑ x, if R < |V x| then w x*|V x|^p else 0)) := by
  have hp₀ : 0 ≤ p := by linarith
  have hp₁ : 0 ≤ p-1 := by linarith
  have hpoint (x : Ω) :
      w x*|J x-V x|^p ≤ (2*R)^(p-1)*(w x*|J x-V x|) +
        (2:ℝ)^p*((if R < |J x| then w x*|J x|^p else 0) +
          (if R < |V x| then w x*|V x|^p else 0)) := by
    let d := |J x-V x|
    have hd : 0 ≤ d := abs_nonneg _
    have hab : d ≤ |J x|+|V x| := by simpa only [d,sub_eq_add_neg,abs_neg] using abs_add_le (J x) (-V x)
    have ha : 0 ≤ (2*R)^(p-1)*(w x*d) := mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg (hw x) hd)
    have hj : 0 ≤ (if R < |J x| then w x*|J x|^p else 0) := by
      split
      · exact mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
      · exact le_rfl
    have hv : 0 ≤ (if R < |V x| then w x*|V x|^p else 0) := by
      split
      · exact mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
      · exact le_rfl
    change w x*d^p ≤ _
    by_cases hD : d ≤ 2*R
    · have he : d^p = d*d^(p-1) := by
        by_cases e : d = 0
        · rw [e,Real.zero_rpow (by linarith : p ≠ 0),zero_mul]
        · calc
            _ = d^(1+(p-1)) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add (lt_of_le_of_ne hd (Ne.symm e)), Real.rpow_one]
      rw [he]
      have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hD hp₁) (mul_nonneg (hw x) hd)
      nlinarith only [h,mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) (add_nonneg hj hv)]
    · have hl : 2*R < d := lt_of_not_ge hD
      rcases le_total |J x| |V x| with h | h
      · have hx : R < |V x| := by linarith only [hl,hab,h]
        have hh := Real.rpow_le_rpow hd (show d ≤ 2*|V x| by linarith only [hab,h]) hp₀
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)] at hh
        rw [ite_eq_left hx]
        nlinarith only [mul_le_mul_of_nonneg_left hh (hw x),ha,hj,
          mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) hj]
      · have hx : R < |J x| := by linarith only [hl,hab,h]
        have hh := Real.rpow_le_rpow hd (show d ≤ 2*|J x| by linarith only [hab,h]) hp₀
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)] at hh
        rw [ite_eq_left hx]
        nlinarith only [mul_le_mul_of_nonneg_left hh (hw x),ha,hv,
          mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) hv]
  exact (Finset.sum_le_sum fun x _ => hpoint x).trans_eq
    (by simp only [Finset.sum_add_distrib,← Finset.mul_sum])

end
end WindowMerge
