module

public import EF.WeightedShadow

@[expose] public section

open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {n a : ℕ}

theorem z_compare (hw : 1 ≤ q) (hn : 0 < n) (a : ℕ) :
    ThreeWise.z n a ≤ z q n a := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := by linarith
  let f := fun i j : ℕ => (n.choose i:ℝ)*n.choose j*((i:ℝ)-j)*q^i
  let I := range (a+1)
  have aux (i j : ℕ) : 0 ≤ f i j + f j i := by
    have b : 0 ≤ ((i:ℝ)-j)*(q^i-q^j) := by
      rcases le_total i j with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
          (sub_nonpos.mpr (pow_le_pow_right₀ hw h))
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (sub_nonneg.mpr (pow_le_pow_right₀ hw h))
    unfold f
    linarith only [mul_nonneg (show 0 ≤ (n.choose i:ℝ)*n.choose j by positivity) b]
  have h : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (f i j + f j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => aux i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i)] at h
  have e : (∑ i ∈ I, ∑ j ∈ I, f i j) =
      moment q n a 1 * ThreeWise.S n a - S q n a * ThreeWise.moment n a 1 := by
    rw [mul_comm (moment q n a 1),mul_comm (S q n a)]
    simp only [moment,ThreeWise.S,S,ThreeWise.moment,Nat.cast_sum,mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f
    ring
  unfold ThreeWise.z z
  rw [div_le_div_iff₀ (mul_pos nn (ThreeWise.S_pos n a)) (mul_pos nn (S_pos hq n a))]
  have b : 0 ≤ moment q n a 1 * ThreeWise.S n a - S q n a * ThreeWise.moment n a 1 := by
    linarith only [h,e]
  linarith only [mul_nonneg nn.le b]

theorem ratio_compare (hw : 1 ≤ q) (n a : ℕ) :
    (ThreeWise.S n (a+1):ℝ) * S q n a ≤ ThreeWise.S n a * S q n (a+1) := by
  rw [ThreeWise.S_succ,Nat.cast_add,S_succ]
  have b : S q n a ≤ (ThreeWise.S n a:ℝ)*q^(a+1) := by
    unfold S ThreeWise.S
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (mem_range.mp hi).le) (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (n.choose (a+1)))]
end EF.Weighted
