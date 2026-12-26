module
public import CrossMany.Short
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Suffix
variable {L m k : ℕ}
local notation "K" => (L:ℝ)

def price (L k : ℕ) :=
  if k < L^3 then 4/(L:ℝ)^28 else exp (-(k:ℝ)/(8*(L:ℝ)^2))

theorem price_nn (L k : ℕ) : 0 ≤ price L k := by unfold price; split <;> positivity

theorem log_big {H : ℝ} (b : 3200 ≤ H) : log H ≤ H/300 := by
  have p : 0 < H := by linarith
  have v : log 3200 ≤ 9 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 3200)).mpr
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : 2.7 ≤ exp 1) 9
    rw [← exp_nat_mul] at u
    norm_num at u
    linarith
  have g := log_le_sub_one_of_pos (by positivity : 0 < H/3200)
  rw [log_div p.ne' (by norm_num)] at g
  linarith

theorem absorb (b : 3200 ≤ K) (l : L^3 ≤ k) :
    4*K^2*(k:ℝ)^2*exp (-(k:ℝ)/(4*K^2)) ≤ price L k := by
  have h : 0 < K := by linarith
  have g : K^3 ≤ k := by exact_mod_cast l
  have p : (0:ℝ) < k := (pow_pos h _).trans_le g
  have e := log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/K^3)
  rw [log_div p.ne' (by positivity),log_pow] at e
  have u : log 4 ≤ log K := log_le_log (by norm_num) (by linarith)
  have v : log (4*K^2*(k:ℝ)^2) ≤ 9*(K/300)+2*(k/K^3) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    norm_num at e ⊢
    linarith [log_big b]
  have w : 9*(K/300)+2*(k/K^3) ≤ (k:ℝ)/(8*K^2) := by
    have y : K ≤ (k:ℝ)/K^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have q : 3200*((k:ℝ)/K^3) ≤ k/K^2 := by
      field_simp
      nlinarith
    linarith [show (k:ℝ)/(8*K^2) = (k/K^2)/8 by ring]
  rw [price,ite_eq_right (not_lt.mpr l),← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp]
  linarith [show -(k:ℝ)/(4*K^2) = -2*(k/(8*K^2)) by ring,
    show -(k:ℝ)/(8*K^2) = -(k/(8*K^2)) by ring]

theorem geometric (b : 3200 ≤ K) (m : ℕ) :
    ∑ i ∈ range m, exp (-((L^3+i:ℕ):ℝ)/(8*K^2)) ≤ 1/K^25 := by
  have h : 0 < K := by linarith
  let t := 8*K^2
  have t0 : 0 < t := by unfold t; positivity
  let f := fun i : ℕ => exp (-((L^3+i:ℕ):ℝ)/t)
  have first : f 0 ≤ 1/K^30 := by
    unfold f t
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_div (by norm_num)
      (by positivity),log_one,log_pow]
    push_cast
    rw [add_zero,show -K^3/(8*K^2) = -K/8 by field_simp]
    linarith [log_big b]
  have step (i : ℕ) : f i ≤ (t+1)*(f i-f (i+1)) := by
    have eq : f i = exp (1/t) * f (i+1) := by
      unfold f
      rw [← exp_add]
      congr 1
      push_cast
      ring
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (1/t)) (by unfold f; positivity : 0 ≤ f (i+1))
    rw [← eq,add_mul,one_mul,div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le,
      div_le_iff₀ t0] at v
    linarith
  trans ∑ i ∈ range m, (t+1)*(f i-f (i+1))
  · exact sum_le_sum (fun i _ => step i)
  rw [← mul_sum,sum_range_sub' f]
  apply le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (by unfold f; positivity : 0 ≤ f m)).trans first)
    (by positivity : 0 ≤ t+1))
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold t
  have k1 : 1 ≤ K := by linarith
  linarith only [pow_le_pow_right₀ k1 (by decide : 25 ≤ 27),pow_le_pow_right₀ k1 (by decide : 28 ≤ 30),
    mul_le_mul_of_nonneg_right b (pow_pos h 27).le,pow_pos h 27]

theorem sum_price (b : 3200 ≤ K) (m : ℕ) :
    ∑ i ∈ range m, price L i ≤ 1/K^20 := by
  have h : 0 < K := by linarith
  trans ∑ i ∈ range (L^3+m), price L i
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => price_nn _ _
  rw [sum_range_add]
  have e : ∑ i ∈ range (L^3), price L i = 4/K^25 := by
    rw [sum_congr rfl (fun i hi => show price L i = 4/K^28 from ite_eq_left (mem_range.mp hi)),
      sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
    field_simp
  rw [e,sum_congr (s₁ := range m) rfl (fun i _ => show price L (L^3+i) = _ from
    ite_eq_right (show ¬L^3+i < L^3 by omega))]
  apply (add_le_add_right (geometric b m) _).trans
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 21 ≤ 25),
    mul_le_mul_of_nonneg_right b (pow_pos h 20).le,pow_pos h 20]
end CrossMany.Suffix
