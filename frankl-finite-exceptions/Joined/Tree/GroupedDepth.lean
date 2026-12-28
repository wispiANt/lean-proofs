module

public import Joined.Tree.GroupedMoments

@[expose] public section

open WindowMerge

namespace WindowTree

/-- Every actual subtree has enough rows for the depth estimate.
At its leaves the completed groups have size q or q+1. -/
def CompletedDepthFit (q : ℕ) : MergeShape → Prop :=
  MergeShape.rec (motive := fun _ => Prop)
    (fun k => q ≤ k+1 ∧ k+1 ≤ q+1 ∧ 2^(.leaf k : MergeShape).height ≤ 2*(k+1))
    (fun l r hL hR => 2^(.split l r : MergeShape).height ≤ 2*(.split l r : MergeShape).rows ∧ hL ∧ hR)

/-- With enough bisection fuel, the depth and leaf-size bounds hold
at each subtree of the actual list of groups. -/
theorem grouped_depth_fit (q rem start count fuel : ℕ) (hq : 0 < q)
    (hc : 0 < count) (hf : count ≤ fuel+1) :
    CompletedDepthFit q (groupedIntervalShape q rem start count fuel) := by
  have hleaf (s : ℕ) :
      CompletedDepthFit q (.leaf (groupIntervalRows q rem s 1-1)) := by
    obtain ⟨hl,hu⟩ := groupIntervalRows_bounds q rem s 1
    have hp : 0 < groupIntervalRows q rem s 1 := by simpa using hq.trans_le (by simpa using hl)
    change q ≤ groupIntervalRows q rem s 1-1+1 ∧ groupIntervalRows q rem s 1-1+1 ≤ q+1 ∧
      1 ≤ 2*(groupIntervalRows q rem s 1-1+1)
    rw [Nat.sub_add_cancel hp]
    exact ⟨by simpa using hl,by simpa using hu,by omega⟩
  have depth (start count fuel : ℕ) (hc' : 0 < count) :
      2^(groupedIntervalShape q rem start count fuel).height ≤
        2*(groupedIntervalShape q rem start count fuel).rows := by
    have h := groupedIntervalShape_height q rem start count fuel hc'
    rw [groupedIntervalShape_rows _ _ _ _ _ hq hc']
    have hrows : count ≤ groupIntervalRows q rem start count :=
      (Nat.le_mul_of_pos_left count hq).trans (groupIntervalRows_bounds ..).1
    omega
  induction fuel generalizing start count with
  | zero =>
    have h : count = 1 := by omega
    subst count
    exact hleaf start
  | succ fuel ih =>
    by_cases h : count ≤ 1
    · have hc' : count = 1 := by omega
      subst count
      exact hleaf start
    · let l := count/2
      let r := count-l
      have hl : 0 < l := by dsimp [l]; omega
      have hr : 0 < r := by dsimp [r,l]; omega
      have hlf : l ≤ fuel+1 := by dsimp [l]; omega
      have hrf : r ≤ fuel+1 := by dsimp [r,l]; omega
      have hdepth := depth start count (fuel+1) hc
      rw [groupedIntervalShape,ite_eq_right h] at hdepth ⊢
      exact ⟨hdepth,ih _ _ hl hlf,ih _ _ hr hrf⟩

/-- The propagated moment at a completed node of sufficient size
is bounded by a constant times b raised to 1.585. -/
theorem completed_depth_moment_bound (t : MergeShape) (hrows : 0 < t.rows)
    (hdepth : 2^t.height ≤ 2*t.rows) (base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge) :
    ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge)*t.rows ≤
      2*(base+2*charge)*(t.rows : ℝ)^(317/200 : ℝ) := by
  have hd : (2 : ℝ)^t.height ≤ 2*t.rows := by exact_mod_cast hdepth
  have hpow : (3/2 : ℝ)^t.height ≤ (2*t.rows : ℝ)^(117/200 : ℝ) := by
    have hp := three_pow_le_row_power t.height
    have ht : 0 < (2 : ℝ)^t.height := by positivity
    rw [div_pow,div_le_iff₀ ht]
    rw [show (317/200 : ℝ) = 117/200+1 by norm_num, Real.rpow_add ht,Real.rpow_one] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hd (by norm_num)) ht.le)
  have ht : (0 : ℝ) < t.rows := Nat.cast_pos.mpr hrows
  have h2 : (2 : ℝ)^(117/200 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  calc
    _ ≤ (base+2*charge)*(3/2 : ℝ)^t.height*t.rows := by gcongr; linarith
    _ ≤ (base+2*charge)*(2*t.rows : ℝ)^(117/200 : ℝ)*t.rows := by gcongr
    _ = (2 : ℝ)^(117/200 : ℝ)*(base+2*charge)*(t.rows : ℝ)^(317/200 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le,
        show (317/200 : ℝ) = 117/200+1 by norm_num,Real.rpow_add ht,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

end WindowTree
