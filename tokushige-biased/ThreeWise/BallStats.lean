module

public import ThreeWise.Frequency

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n a b : ℕ}

theorem S_pos (n a : ℕ) : 0 < (S n a:ℝ) := by exact_mod_cast S_positive n a

theorem z_nonneg (n a : ℕ) : 0 ≤ z n a := by
  unfold z moment
  positivity

theorem z_bound (hn : 0 < n) (a : ℕ) : z n a * n ≤ a := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos n a
  unfold z
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_left_comm (a:ℝ),mul_comm (n:ℝ)]
  apply mul_le_mul_of_nonneg_right _ nn.le
  unfold moment S
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_one,mul_comm (a:ℝ)]
  exact mul_le_mul_of_nonneg_left (by rw [mem_range] at hi; exact_mod_cast
    (show i ≤ a by omega)) (by positivity)

theorem z_lt (hn : a < n) : z n a < 1 := by
  have := z_bound (show 0 < n by omega) a
  have : (a:ℝ) < n := by exact_mod_cast hn
  nlinarith

theorem z_mono (hn : 0 < n) : Monotone (z n) := by
  apply monotone_nat_of_le_succ
  intro a
  have h := z_bound hn a
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos n a
  have add : moment n (a+1) 1 = moment n a 1 + n.choose (a+1)*((a:ℝ)+1) := by
    unfold moment
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,pow_one]
  have he : z n a * (n*S n a:ℝ) = moment n a 1 := div_mul_cancel₀ _ (by positivity)
  unfold z at ⊢
  rw [le_div_iff₀ (mul_pos nn (S_pos _ _)),add,S_succ,Nat.cast_add]
  change z n a * _ ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right (h.trans (show (a:ℝ) ≤ a+1 by linarith))
    (Nat.cast_nonneg (α := ℝ) (n.choose (a+1)))]

@[simp] theorem z_zero (n : ℕ) : z n 0 = 0 := by simp [z,moment]

theorem z_step (hn : 0 < n) (ha : a < n) :
    z n (a+1)*a ≤ z n a*((a:ℝ)+1) := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos n a
  have hT := S_pos n (a+1)
  unfold z
  field_simp
  linarith only [slot_deletion ha]

theorem z_mass (n a : ℕ) :
    moment n (a+1) 1 = n*S n a - moment n a 1 := by
  unfold moment S
  rw [sum_range_succ' _ (a+1)]
  simp only [pow_one,Nat.cast_zero,mul_zero,add_zero,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ n
  · have := Nat.choose_succ_right_eq n i
    rw [mul_comm (n:ℝ),← mul_sub,← Nat.cast_sub h]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt (show n < i by omega),
      Nat.choose_eq_zero_of_lt (show n < i+1 by omega)]
    simp

theorem z_identity (hn : 0 < n) (a : ℕ) :
    z n (a+1) * S n (a+1) = (1-z n a)*S n a := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hS := S_pos n a
  have hT := S_pos n (a+1)
  unfold z
  rw [z_mass]
  field_simp

theorem W_anti (hd : b ≤ 4) {x y : ℝ} (h : x ≤ y) : W b y ≤ W b x := by
  have h1 : (b:ℝ) ≤ 4 := by exact_mod_cast hd
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (by positivity)) _) (by linarith)

end ThreeWise
