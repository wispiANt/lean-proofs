module

-- Trimmed copy for the unequal-bias theorem: imports changed only.
-- Adapted from erdos-frankl-cross EF.WeightedSlots (Apache-2.0). Local dependencies and above-half scope.
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Ring.Pow
public import Many.Weight
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
-- Weighted adaptation of ThreeWise.Slots.
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable (q : ℝ)

def moment (m a d : ℕ) : ℝ := ∑ r ∈ range (a+1), (m.choose r : ℝ) * q^r * (r:ℝ)^d

theorem mass (m a : ℕ) : moment q m a 0 = (S q m a : ℝ) := by simp [moment,S]

/-- Each rank-r output comes either from deleting an empty slot, or from
deleting one of r+1 occupied slots at the next rank. -/
theorem delete_slots {m a : ℕ} (h : a < m) (f : ℕ → ℝ) :
    (∑ r ∈ range (a+1), (m.choose r : ℝ) * q^r * (q*(m:ℝ)+a+1-(1+q)*(r:ℝ)) * f r) =
    ∑ r ∈ range (a+2), (m.choose r : ℝ) * q^r *
      (((a:ℝ)+1-r)*f r + r*f (r-1)) := by
  let u := fun r => (m.choose r : ℝ) * q^r * ((a:ℝ)+1-r)*f r
  let v := fun r => (m.choose r : ℝ) * q^r * r * f (r-1)
  have splitSum : (∑ r ∈ range (a+2), (m.choose r : ℝ) * q^r *
      (((a:ℝ)+1-r)*f r + r*f (r-1))) =
      (∑ r ∈ range (a+2), u r) + ∑ r ∈ range (a+2), v r := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold u v
    ring
  rw [splitSum,sum_range_succ u,sum_range_succ' v,
    show u (a+1) = 0 by simp [u],show v 0 = 0 by simp [v],add_zero,add_zero,
    ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have le : r ≤ m := by rw [mem_range] at hr; omega
  have count : (m.choose (r+1) : ℝ) * ((r:ℝ)+1) = (m.choose r : ℝ) * (m-r : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq m r
  rw [Nat.cast_sub le] at count
  unfold u v
  rw [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination -q^r*q*f r*count

private theorem rank_variance (hq : 0 < q) (m a : ℕ) :
    moment q m a 1 ^ 2 ≤ moment q m a 0 * moment q m a 2 := by
  let w := fun i => (m.choose i : ℝ)*q^i
  let I := range (a+1)
  have h : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, w i * w j * ((i:ℝ)-j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by unfold w; positivity
  have e : (∑ i ∈ I, ∑ j ∈ I, w i * w j * ((i:ℝ)-j)^2) =
      moment q m a 2 * moment q m a 0 + moment q m a 0 * moment q m a 2 -
      2 * (moment q m a 1 * moment q m a 1) := by
    unfold moment
    simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold w
    ring
  linarith only [h,e]

/-- Denominator-cleared monotonicity of mean rank divided by cap. -/
theorem slot_deletion (hq : 0 < q) {m a : ℕ} (h : a < m) :
    (a:ℝ) * moment q m (a+1) 1 * (S q m a : ℝ) ≤
      ((a:ℝ)+1) * moment q m a 1 * (S q m (a+1) : ℝ) := by
  have e₀ : (q*(m:ℝ)+a+1)*moment q m a 0 - (1+q)*moment q m a 1 =
      ((a:ℝ)+1)*moment q m (a+1) 0 := by
    refine Eq.trans ?_ ((delete_slots q h (fun _ => 1)).trans ?_)
    · simp only [moment,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    · simp only [moment,mul_sum]
      exact sum_congr rfl fun i _ => by ring
  have e₁ : (q*(m:ℝ)+a+1)*moment q m a 1 - (1+q)*moment q m a 2 =
      (a:ℝ)*moment q m (a+1) 1 := by
    refine Eq.trans ?_ ((delete_slots q h (fun i => (i:ℝ))).trans ?_)
    · simp only [moment,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    · simp only [moment,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0
      · simp [hi]
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      ring
  rw [← mass,← mass,← e₁,mul_right_comm _ (moment q m a 1),← e₀]
  linarith only [mul_le_mul_of_nonneg_left (rank_variance q hq m a) (show 0 ≤ 1+q by positivity)]

end EF.Weighted
