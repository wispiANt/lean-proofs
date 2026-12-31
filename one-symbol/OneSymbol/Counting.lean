module
public import OneSymbol.Law

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma Real
open scoped Classical
variable {n : ℕ} {p t b m s : ℝ}

theorem exp_pow_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n ≤ exp (n*x) := by
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by linarith)
  linarith [Real.add_one_le_exp x]

theorem large_tail (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (b : ℝ) :
    avg p (fun S : Sites n => flag (b < S.card)) ≤ exp (n*p-b/2) := by
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have ht : avg p (fun S : Sites n => (2:ℝ)^S.card) = (1+p)^n := by
    have hh := sum_pow_mul_pow_powerset (univ : Sites n) (p*2) (1-p)
    rw [powerset_univ,card_univ,Fintype.card_fin,show p*2+(1-p) = 1+p by ring] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro S _
    rw [biasedW,mul_pow]
    ring
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  unfold avg
  rw [sum_mul]
  refine le_trans ?_ (ht.le.trans (exp_pow_bound p hp n))
  apply sum_le_sum
  intro S _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (biasedW_nonneg hp hp1 S)
  dsimp only
  by_cases h : b < S.card
  · rw [flag_yes h,one_mul, ← log_le_log_iff (exp_pos _) (by positivity), log_exp,log_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  rw [flag_no h,zero_mul]
  positivity

def costBound (s b m : ℝ) := 2*m*log s + (b+2*m)/s

theorem count_deletions (hs : 1 ≤ s) (Z : Sites n) (hz : (Z.card : ℝ) ≤ b+2*m) :
    ∑ S : Sites n, flag (S ⊆ Z ∧ ((Z \ S).card : ℝ) ≤ 2*m) ≤ exp (costBound s b m) := by
  have hs0 : 0 < s := by linarith
  have hlog : 0 ≤ log s := log_nonneg hs
  have he := sum_pow_mul_pow_powerset Z 1 (1/s)
  simp only [one_pow,one_mul] at he
  calc
    _ ≤ ∑ S : Sites n, if S ⊆ Z then exp (2*m*log s) * (1/s)^(Z.card-S.card) else 0 := by
      apply sum_le_sum
      intro S _
      by_cases h : S ⊆ Z
      · rw [ite_eq_left h]
        by_cases hsize : ((Z \ S).card : ℝ) ≤ 2*m
        · rw [flag_yes (And.intro h hsize),one_div,inv_pow,← div_eq_mul_inv,
            le_div_iff₀ (by positivity),one_mul,← log_le_log_iff (by positivity) (exp_pos _),
            log_pow,log_exp]
          rw [card_sdiff_of_subset h] at hsize
          exact mul_le_mul_of_nonneg_right hsize hlog
        rw [flag_no (show ¬ (S ⊆ Z ∧ ((Z \ S).card : ℝ) ≤ 2*m) from fun hh => hsize hh.2)]
        positivity
      simp [h,flag]
    _ = exp (2*m*log s) * (1+1/s)^Z.card := by
      rw [← sum_filter,← mul_sum,show univ.filter (fun S => S ⊆ Z) = Z.powerset by ext; simp,he]
    _ ≤ _ := by
      rw [costBound,exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine (exp_pow_bound _ (by positivity) _).trans (exp_le_exp.mpr ?_)
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right hz hs0.le

end OneSymbol
