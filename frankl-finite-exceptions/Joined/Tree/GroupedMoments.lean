module

public import Joined.Tree.GroupedShape

@[expose] public section

open WindowMerge

namespace WindowTree

/-- Bisecting an interval of groups requires at most the depth of the
integer-half tree, even when evaluation stops at the fuel limit. -/
theorem groupedIntervalShape_height (q rem start count fuel : ℕ) (hc : 0 < count) :
    2^(groupedIntervalShape q rem start count fuel).height ≤ 2*count-1 := by
  induction fuel generalizing start count with
  | zero => simp [groupedIntervalShape, MergeShape.height]; omega
  | succ fuel ih =>
    rw [groupedIntervalShape]
    split_ifs with h
    · simp [MergeShape.height]; omega
    · let l := count/2
      let r := count-l
      let dl := (groupedIntervalShape q rem start l fuel).height
      let dr := (groupedIntervalShape q rem (start+l) r fuel).height
      change 2^(max dl dr+1) ≤ 2*count-1
      have hL : 2^dl ≤ 2*l-1 := ih start l (by dsimp [l]; omega)
      have hR : 2^dr ≤ 2*r-1 := ih (start+l) r (by dsimp [r,l]; omega)
      by_cases hlr : dl ≤ dr
      · rw [max_eq_right hlr, pow_succ]
        cases h' : dr with
        | zero => simp; omega
        | succ j =>
          rw [h',pow_succ] at hR
          rw [pow_succ]
          dsimp [r,l] at *
          omega
      · rw [max_eq_left (le_of_not_ge hlr),pow_succ]
        dsimp [l] at *
        omega

/-- A local moment charge bounded linearly in the number of rows is
summable after scaling by the factor (3/2) at each completed merge. -/
theorem tree_linear_loss_moment (t : MergeShape) (moment : MergeShape → ℝ)
    (base charge : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ l r, moment (.split l r) ≤ (3/2)*(moment l + moment r) +
      charge * (.split l r : MergeShape).rows) :
    moment t ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge) * t.rows := by
  have mono (a b : ℕ) (hab : a ≤ b) :
      (base+2*charge)*(3/2 : ℝ)^a-2*charge ≤
        (base+2*charge)*(3/2 : ℝ)^b-2*charge :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab)
      (by positivity)) _
  induction t with
  | leaf n => simpa [MergeShape.height] using hleaf n
  | split l r ihl ihr =>
    let d := max l.height r.height
    have hL := ihl.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_left ..))
      (Nat.cast_nonneg l.rows))
    have hR := ihr.trans (mul_le_mul_of_nonneg_right (mono _ d (le_max_right ..))
      (Nat.cast_nonneg r.rows))
    have h := hstep l r
    simp only [MergeShape.rows, Nat.cast_add, MergeShape.height]
    change moment (.split l r) ≤ ((base+2*charge)*(3/2 : ℝ)^(d+1)-2*charge) *
      ((l.rows : ℝ)+(r.rows : ℝ))
    rw [show (.split l r : MergeShape).rows = l.rows+r.rows from rfl, Nat.cast_add] at h
    refine h.trans ?_
    calc
      _ ≤ (3/2)*(((base+2*charge)*(3/2 : ℝ)^d-2*charge)* l.rows +
          ((base+2*charge)*(3/2 : ℝ)^d-2*charge)*r.rows) +
          charge*((l.rows : ℝ)+(r.rows : ℝ)) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The actual completed-group shape has the moment growth (b^{1.585})
when the local moment charges are bounded linearly in its row counts. -/
theorem groupedIntervalShape_moment (q rem start count fuel : ℕ) (hq : 0 < q)
    (hcount : 0 < count) (moment : MergeShape → ℝ) (base charge : ℝ)
    (hb : 0 ≤ base) (hc : 0 ≤ charge)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ l r, moment (.split l r) ≤ (3/2)*(moment l + moment r) +
      charge * (.split l r : MergeShape).rows) :
    let t := groupedIntervalShape q rem start count fuel
    moment t ≤ 2*(base+2*charge)*(t.rows : ℝ)^(317/200 : ℝ) := by
  intro t
  have hrows : count ≤ t.rows := by
    rw [groupedIntervalShape_rows q rem start count fuel hq hcount]
    exact (Nat.le_mul_of_pos_left count hq).trans (groupIntervalRows_bounds ..).1
  have hh : (2 : ℝ)^t.height ≤ 2*t.rows := by
    exact_mod_cast (show 2^t.height ≤ 2*t.rows from
      (groupedIntervalShape_height q rem start count fuel hcount).trans
        (by omega))
  have hpow : (3/2 : ℝ)^t.height ≤ (2*t.rows : ℝ)^(117/200 : ℝ) := by
    have hp := three_pow_le_row_power t.height
    have ht : 0 < (2 : ℝ)^t.height := by positivity
    rw [div_pow,div_le_iff₀ ht]
    rw [show (317/200 : ℝ) = 117/200+1 by norm_num, Real.rpow_add ht, Real.rpow_one] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.le hh (by norm_num)) ht.le)
  have hp₂ := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
    (show (117/200 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at hp₂
  have hb' : 0 ≤ base+2*charge := by positivity
  calc
    _ ≤ ((base+2*charge)*(3/2 : ℝ)^t.height-2*charge) * t.rows :=
      tree_linear_loss_moment t moment base charge hb hc hleaf hstep
    _ ≤ (base+2*charge)*(2*t.rows : ℝ)^(117/200 : ℝ) * t.rows := by
      gcongr
      linarith only [hc, mul_le_mul_of_nonneg_left hpow hb']
    _ = (2 : ℝ)^(117/200 : ℝ)*(base+2*charge)*(t.rows : ℝ)^(317/200 : ℝ) := by
      have ht : (0 : ℝ) < t.rows := Nat.cast_pos.mpr (hcount.trans_le hrows)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _),
        show (317/200 : ℝ) = 117/200+1 by norm_num, Real.rpow_add ht, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₂ hb') (by positivity)

end WindowTree
