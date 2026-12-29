module

public import Myers.LimitRatio

@[expose] public section

namespace Myers.K7.Limit

def alpha (o : Bool) (s : ℕ) : ℚ := if s=2 then (if o then 1/30 else 1/10) else 1/15
def beta (o : Bool) (s : ℕ) : ℚ := if s=2 ∧ o=true then 1/200 else 1/30
def kappa (o : Bool) (s : ℕ) : ℚ := if s=2 ∧ o=false then 4/5 else 7/20
def bar (o : Bool) (s : ℕ) : ℚ := if o then 2*((s:ℚ)+1) else 1

theorem alpha_pos (o : Bool) (s : ℕ) : 0 < alpha o s := by unfold alpha; split_ifs <;> norm_num
theorem alpha_le_one (o : Bool) (s : ℕ) : alpha o s ≤ 1 := by unfold alpha; split_ifs <;> norm_num
theorem beta_pos (o : Bool) (s : ℕ) : 0 < beta o s := by unfold beta; split_ifs <;> norm_num
theorem beta_le_one (o : Bool) (s : ℕ) : beta o s ≤ 1 := by unfold beta; split_ifs <;> norm_num
theorem kappa_pos (o : Bool) (s : ℕ) : 0 < kappa o s := by unfold kappa; split_ifs <;> norm_num
theorem kappa_le_one (o : Bool) (s : ℕ) : kappa o s ≤ 1 := by unfold kappa; split_ifs <;> norm_num
theorem kappa_nonneg (o : Bool) (s : ℕ) : 0 ≤ kappa o s := (kappa_pos _ _).le
theorem bar_pos (o : Bool) (s : ℕ) : 0 < bar o s := by unfold bar; split <;> positivity

theorem alpha_lt (o : Bool) (s : ℕ) : alpha o s < kappa o s + beta o s := by
  unfold alpha beta kappa
  split_ifs <;> norm_num

end Myers.K7.Limit
