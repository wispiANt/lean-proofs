module

public import Joined.WindowMerge.JointSlotExpansion
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

theorem choose_two_disjoint_degrees (n j k : ℕ) :
    (n.choose j:ℝ)*((n-j).choose k:ℝ) =
      (n.descFactorial (j+k):ℝ)/((j.factorial:ℝ)*k.factorial) := by
  have hn : (n-j).descFactorial k * n.descFactorial j = n.descFactorial (j+k) := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right j k)
    rw [Nat.add_comm j k,Nat.add_sub_cancel] at h
    simpa only [Nat.add_comm] using h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hn
  rw [← hn]
  push_cast
  field_simp [show (j.factorial:ℝ) ≠ 0 by positivity,show (k.factorial:ℝ) ≠ 0 by positivity]

/-- The shared Poisson count supplies the exact coefficient at every
pair of degrees in the two-kind product, including the constant
coefficient contributed by the reset atom. -/
theorem joint_reset_poisson_coefficient_exact (l t u : ℝ) (hl : 0 < l) (j k : ℕ) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      ((n.val.choose j:ℝ)*((n.val-j).choose k:ℝ)*(t/l)^j*(u/l)^k)) =
      (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))*resetPoissonCoefficient l (j+k) := by
  by_cases hz : j+k = 0
  · have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j
    subst k
    simp [resetPoissonCoefficient,reset_count_mass_sum]
  · simp only [choose_two_disjoint_degrees]
    let a := (t/l)^j*(u/l)^k/((j.factorial:ℝ)*k.factorial)
    let F (n : ℕ) := (n.descFactorial (j+k):ℝ)*a
    have hF (n : ℕ) :
        (n.descFactorial (j+k):ℝ)/((j.factorial:ℝ)*k.factorial)*(t/l)^j*(u/l)^k = F n := by
      dsimp only [F,a]
      ring
    simp only [hF]
    rw [reset_count_expectation]
    have hzero : F 0 = 0 := by
      dsimp only [F]
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Nat.pos_of_ne_zero hz),Nat.cast_zero,zero_mul]
    simp only [hzero,sub_zero,zero_add,F]
    have he (n : ℕ) : poissonMass l n*((n.descFactorial (j+k):ℝ)*a) =
        a*((n.descFactorial (j+k):ℝ)*poissonMass l n) := by ring
    simp only [he,← Finset.mul_sum,poisson_truncated_factorial_moment]
    rw [resetPoissonCoefficient,ite_eq_right hz]
    have hs : a*l^(j+k) = (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ)) := by
      dsimp only [a]
      rw [pow_add,div_pow,div_pow]
      field_simp [hl.ne',show (j.factorial:ℝ) ≠ 0 by positivity,show (k.factorial:ℝ) ≠ 0 by positivity]
    rw [← mul_assoc,hs]

end WindowMerge
