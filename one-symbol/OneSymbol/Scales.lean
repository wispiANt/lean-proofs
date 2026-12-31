module
public import OneSymbol.Pieces

@[expose] public noncomputable section
namespace OneSymbol
open Real

variable {x A : ℝ} {n k L : ℕ}

theorem first_scale (hx : 10^13 ≤ x) (hk : (k : ℝ) = exp (100*x)) (i : ℕ)
    (hi : exp (-A) ≤ (1/((k:ℝ)-1) * exp (99*x))^i) : (i:ℝ) ≤ 2*A/x := by
  have hk2 : 2 ≤ (k:ℝ) := by rw [hk]; linarith [add_one_le_exp (100*x)]
  have h : 1/((k:ℝ)-1) * exp (99*x) ≤ exp (-(x/2)) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by linarith : 0 < (k:ℝ)-1)]
    have he : exp (-(x/2)) * k = exp (99*x) * exp (x/2) := by
      rw [hk,← exp_add,← exp_add]
      congr 1
      ring
    have ht : 2 ≤ exp (x/2) := by linarith [add_one_le_exp (x/2)]
    have hn := mul_le_mul_of_nonneg_left ht (exp_pos (99*x)).le
    rw [← he] at hn
    have hsmall : exp (-(x/2)) ≤ exp (99*x) := exp_le_exp.mpr (by linarith)
    linarith
  have hp : 0 < (k:ℝ)-1 := by linarith
  have hh := hi.trans (pow_le_pow_left₀ (by positivity) h i)
  rw [← exp_nat_mul, exp_le_exp] at hh
  rw [le_div_iff₀ (by linarith : 0 < x)]
  linarith

theorem last_scale (hx : 10^13 ≤ x) (hn : log ((n:ℝ)+1) ≤ 203*x)
    (ha : exp (100*x) ≤ A) (hl : (L:ℝ) ≤ 2*exp (8*x)) (j : ℕ)
    (hj : (1/((n:ℝ)+1))^(L^4+1) * exp (99*x)^j ≤ exp (98*x)^j) :
    ((L^4+j : ℕ) : ℝ) ≤ 2*A/x ∧ ((L^4+j : ℕ) : ℝ) * exp (-(97*x)) ≤ 1/10 := by
  have hx0 : 0 < x := by linarith
  have hlog := log_le_log (by positivity) hj
  rw [log_mul (by positivity) (by positivity),log_pow,one_div,log_inv,log_pow,log_pow,
    log_exp,log_exp] at hlog
  push_cast at hlog
  have hj' : (j:ℝ) ≤ 203*((L:ℝ)^4+1) := by
    apply le_of_mul_le_mul_right _ hx0
    linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (L:ℝ)^4+1)]
  have hl' := pow_le_pow_left₀ (Nat.cast_nonneg L) hl 4
  rw [mul_pow,← exp_nat_mul,show (↑(4:ℕ):ℝ)*(8*x) = 32*x by norm_num; ring] at hl'
  have hs : ((L^4+j : ℕ) : ℝ) ≤ exp (33*x) := by
    rw [show 33*x = 32*x+x by ring, exp_add]
    push_cast
    have hone : 1 ≤ exp (32*x) := one_le_exp (by positivity)
    have hb : 4000 ≤ exp x := by linarith [add_one_le_exp x]
    linarith [mul_le_mul_of_nonneg_left hb (exp_pos (32*x)).le]
  constructor
  · rw [le_div_iff₀ hx0]
    have h := mul_le_mul hs (le_trans (by linarith : x ≤ x+1) (add_one_le_exp x))
      hx0.le (exp_pos _).le
    rw [← exp_add] at h
    have h' := h.trans (exp_le_exp.mpr (show 33*x+x ≤ 100*x by linarith))
    linarith [exp_pos (100*x)]
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  rw [← exp_add,show 33*x + -(97*x) = -(64*x) by ring,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (64*x)])

theorem scale_rate (hx : 10^13 ≤ x) (hn : log ((n:ℝ)+1) ≤ 203*x) (hn2 : 2 ≤ n) :
    Rate n (exp (-(97*x))) (exp (98*x)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hp : 0 < (n:ℝ) := by linarith
  have hn1 := (log_le_log hp (by linarith : (n:ℝ) ≤ n+1)).trans hn
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hc : 6*240^3 / log 2 ≤ 10^9 := by
    rw [div_le_iff₀ (by linarith : 0 < log 2)]
    linarith
  have hq : exp (-(97*x)) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (97*x)])
  have he : 10^9 * (203*x) ≤ exp x * (1/2) := by
    have hl : x/2 ≤ exp (x/2) := by linarith [add_one_le_exp (x/2)]
    have hr : 10^12 ≤ exp (x/2) := by linarith
    have h := mul_le_mul hl hr (by norm_num) (exp_pos _).le
    rw [← exp_add, add_halves] at h
    linarith
  unfold Rate
  rw [div_le_iff₀ (exp_pos _),mul_right_comm (exp _),← exp_add,
    show -(97*x)+98*x=x by ring]
  exact (mul_le_mul hc hn1 (log_nonneg (by linarith)) (by norm_num)).trans
    (he.trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le))

theorem plan_exists (hx : 10^13 ≤ x) (hk : (k : ℝ) = exp (100*x))
    (hn : log ((n:ℝ)+1) ≤ 203*x) (hn2 : 2 ≤ n)
    (ha : exp (100*x) ≤ A) (hb : A ≤ exp (103*x)) :
    Nonempty (Plan n (1/((k:ℝ)-1)) (exp (-A)) (4*A) (2*A/x)) := by
  let L := ⌈exp (8*x)⌉₊
  have hl : exp (8*x) ≤ L := Nat.le_ceil _
  have hl1 : (L:ℝ) ≤ 2*exp (8*x) := by
    have h : (L:ℝ) < exp (8*x)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith [add_one_le_exp (8*x)]
  refine ⟨⟨exp (-(97*x)),exp (99*x),exp (98*x),L,hn2,(exp_pos _).le,
    exp_le_one_iff.mpr (by linarith),exp_pos _,exp_pos _,?_,scale_rate hx hn hn2,
    first_scale hx hk,last_scale hx hn ha hl1,?_⟩⟩
  · exact_mod_cast (show (10:ℝ) ≤ L by linarith [add_one_le_exp (8*x)])
  have hnA : 0 < A := (exp_pos _).trans_le ha
  have hm : 2*A/x ≤ 2*A := div_le_self (by positivity) (by linarith)
  have hsum : 4*A+2*A/x ≤ 6*exp (103*x) := by linarith
  apply (mul_le_mul_of_nonneg_right hsum (exp_pos _).le).trans
  rw [mul_assoc,← exp_add, show 103*x + -(97*x) = 6*x by ring]
  have ht : 60 ≤ exp (2*x) := by linarith [add_one_le_exp (2*x)]
  have hu := mul_le_mul_of_nonneg_left ht (exp_pos (6*x)).le
  rw [← exp_add,show 6*x+2*x = 8*x by ring] at hu
  linarith

end OneSymbol
