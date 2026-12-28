module

public import Joined.WindowMerge.UnevenTree

@[expose] public section

open WindowMerge

namespace WindowTree

/-- The upper tree repeatedly takes integer halves of the list of groups.
Each leaf represents one completed group. -/
noncomputable def groupBisection (n : ℕ) : MergeShape :=
  if h : 1 < n then
    .split (groupBisection (n / 2)) (groupBisection (n - n / 2))
  else .leaf 0
termination_by n
decreasing_by all_goals omega

theorem groupBisection_count (n : ℕ) (hn : 0 < n) : (groupBisection n).rows = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [groupBisection]
    split
    · rename_i h
      have h₁ := ih (n/2) (by omega) (by omega)
      have h₂ := ih (n - n/2) (by omega) (by omega)
      simp only [MergeShape.rows] at *
      omega
    · rename_i h
      simpa [MergeShape.rows] using (by omega : 1 = n)

theorem groupBisection_balanced (n : ℕ) : (groupBisection n).IsBalanced 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [groupBisection]
    split
    · rename_i h
      have h₁ := ih (n/2) (by omega)
      have h₂ := ih (n - n/2) (by omega)
      change (_ ≤ _ ∧ _ ≤ _ ∧ _ ∧ _)
      rw [groupBisection_count _ (by omega), groupBisection_count _ (by omega)]
      exact ⟨by omega, by omega, h₁, h₂⟩
    · simp [MergeShape.IsBalanced]

/-- The exact depth needed for moment propagation through uneven integer
halves. The one-group leaf is handled separately. -/
theorem groupBisection_height (n : ℕ) (hn : 0 < n) :
    2^(groupBisection n).height ≤ 2*n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [groupBisection]
    split
    · rename_i h
      let l := n/2
      let r := n - n/2
      let hL := (groupBisection l).height
      let hR := (groupBisection r).height
      change 2^(max hL hR + 1) ≤ 2*n - 1
      have h₁ : 2^hL ≤ 2*l - 1 := ih l (by dsimp [l]; omega) (by dsimp [l]; omega)
      have h₂ : 2^hR ≤ 2*r - 1 := ih r (by dsimp [r]; omega) (by dsimp [r]; omega)
      have hl : l ≤ r := by dsimp [l, r]; omega
      by_cases hLR : hL ≤ hR
      · rw [max_eq_right hLR, pow_succ]
        by_cases hz : hR = 0
        · rw [hz, pow_zero]
          omega
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
          rw [hk, pow_succ] at h₂ ⊢
          dsimp [r] at *
          omega
      · rw [max_eq_left (Nat.le_of_not_ge hLR), pow_succ]
        dsimp [l] at *
        omega
    · rename_i h
      simp only [MergeShape.height, pow_zero]
      omega

set_option exponentiation.threshold 400 in
/-- The exponent 1.585 in §25.2 bounds the factor from a binary split. -/
theorem three_pow_le_row_power (j : ℕ) : (3 : ℝ)^j ≤ ((2 : ℝ)^j)^(317/200 : ℝ) := by
  have h : (3 : ℝ) ≤ (2 : ℝ)^(317/200 : ℝ) := by
    have h1 : (3 : ℝ)^200 ≤ (2 : ℝ)^317 := by exact_mod_cast (by decide : (3 : ℕ)^200 ≤ 2^317)
    have h2 := Real.rpow_le_rpow (show 0 ≤ (3 : ℝ)^200 by positivity) h1
      (show 0 ≤ (1/200 : ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
    norm_num at h2
    simpa [div_eq_mul_inv] using h2
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (by norm_num) h j

/-- For the upper bisection, a bounded additive moment loss per merge
keeps the moment below a constant times the row count to power 1.585.
Units here are completed groups, each already incorporating its
within-group leaf and pair estimates. -/
theorem groupBisection_moment (n : ℕ) (hn : 0 < n) (base : ℝ) (hb : 0 ≤ base)
    (moment loss : MergeShape → ℝ) (hloss : ∀ t, 0 ≤ loss t ∧ loss t ≤ 1)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, moment (.split x y) ≤ (3/2)*(moment x+moment y)+loss (.split x y)) :
    moment (groupBisection n) ≤ 2 * (base + 1) * (n : ℝ)^(317/200 : ℝ) := by
  let t := groupBisection n
  have hrows : t.rows = n := groupBisection_count n hn
  have hcap := balanced_tree_cap_budget t loss (fun u => (hloss u).2)
  have hm := uneven_tree_moment base (3/2) hb (by norm_num) moment loss
    (fun u => (hloss u).1) hleaf hstep t
  have hmul : moment t ≤ (3/2 : ℝ)^t.height * ((base+1) * n) := by
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hrows] at hcap ⊢
    linarith
  have hh : (2 : ℝ)^t.height ≤ 2*n := by
    exact_mod_cast (show 2^t.height ≤ 2*n from (groupBisection_height n hn).trans (Nat.sub_le _ _))
  have hpow : (3/2 : ℝ)^t.height ≤ (2*n : ℝ)^(117/200 : ℝ) := by
    have hp := three_pow_le_row_power t.height
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^t.height)]
    have htwo : (0 : ℝ) < (2 : ℝ)^t.height := by positivity
    have he : ((2 : ℝ)^t.height)^(317/200 : ℝ) =
        ((2 : ℝ)^t.height)^(117/200 : ℝ) * (2 : ℝ)^t.height := by
      rw [show (317/200 : ℝ) = 117/200 + 1 by norm_num, Real.rpow_add htwo, Real.rpow_one]
    rw [he] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow htwo.le hh (by norm_num)) htwo.le)
  calc
    _ ≤ _ := hmul
    _ ≤ (2*n : ℝ)^(117/200 : ℝ) * ((base+1) * n) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 : ℝ)^(117/200 : ℝ) * (base+1) * (n : ℝ)^(317/200 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n),
        show (317/200 : ℝ) = 117/200 + 1 by norm_num,
        Real.rpow_add (by exact_mod_cast hn), Real.rpow_one]
      ring
    _ ≤ _ := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (117/200 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

end WindowTree
