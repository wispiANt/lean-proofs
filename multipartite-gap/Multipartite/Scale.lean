module
public import Multipartite.Statements
@[expose] public section
open Filter Real
namespace Gap

def FixedMultiples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R n : ℕ, 0 < R ∧ (2-ε)*R ≤ (n:ℝ) ∧
    ∀ᶠ m : ℕ in atTop, ∀ k r : ℕ, 2 ≤ k → k ≤ 2^m → R*m ≤ r →
      ∃ G : Graph k r, G.Spanning ∧ n*m ≤ G.cost

theorem eventually_const_lt_linear (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, A < B*m := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (A/B))] with m hm
  exact (div_lt_iff₀' hB).mp hm

theorem lower_of_fixed (h : FixedMultiples) : Lower := by
  intro ε he
  obtain ⟨R,n,hR,hn,hm⟩ := h (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / (2*R), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N*R), eventually_ge_atTop (2*R),
    eventually_const_lt_linear (2*R) (show 0 < ε/2 by positivity)] with r hr hr' hε k hk hkr
  let m := r/R
  have hm : N ≤ m := (Nat.le_div_iff_mul_le hR).mpr hr
  have hm' : R*m ≤ r := by rw [mul_comm]; exact Nat.div_mul_le_self r R
  have hu : (r:ℝ) < R*((m:ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ r hR
  have hlr : 2*(R:ℝ) ≤ r := by exact_mod_cast hr'
  have hkm : k ≤ 2^m := by
    have hs : log 2 / (2*R) * r ≤ m * log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left
        (show (r:ℝ) ≤ m * (2*(R:ℝ)) by linarith) hl.le]
    have := hkr.trans (exp_le_exp.mpr hs)
    rw [exp_nat_mul, exp_log (by norm_num)] at this
    exact_mod_cast this
  obtain ⟨G,hG,hcost⟩ := hN m hm k r hk hkm hm'
  refine ⟨G,hG,?_⟩
  have h₁ : (R:ℝ)*m ≤ r := by exact_mod_cast hm'
  have h₂ : (n:ℝ)*m ≤ G.cost := by exact_mod_cast hcost
  linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h₁ he.le]


theorem eventually_poly_lt_exp (A : ℝ) (d : ℕ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, A * (m : ℝ)^d < exp (B*m) := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_const_lt_linear (A * (d+1).factorial) (pow_pos hB (d+1))] with m hm h
  refine lt_of_lt_of_le ?_ (pow_div_factorial_le_exp (B*m) (by positivity) (d+1))
  rw [lt_div_iff₀ (by positivity), mul_pow, pow_succ (m : ℝ)]
  linarith [mul_lt_mul_of_pos_right h (show 0 < (m : ℝ)^d by positivity)]

theorem eventually_linear_lt_exp (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, A*m < exp (B*m) := by
  simpa using eventually_poly_lt_exp A 1 hB

theorem eventually_poly_mul_exp_lt_exp (A : ℝ) (d : ℕ) {B C : ℝ} (h : B < C) :
    ∀ᶠ m : ℕ in atTop, A * (m:ℝ)^d * exp (B*m) < exp (C*m) := by
  filter_upwards [eventually_poly_lt_exp A d (sub_pos.mpr h)] with m hm
  rwa [sub_mul,exp_sub,lt_div_iff₀ (exp_pos _)] at hm

theorem eventually_exp_lt_exp (A : ℝ) {B C : ℝ} (h : B < C) :
    ∀ᶠ m : ℕ in atTop, A * exp (B*m) < exp (C*m) := by
  simpa using eventually_poly_mul_exp_lt_exp A 0 h

theorem eventually_poly_mul_exp_neg_lt (A : ℝ) (d : ℕ) {B δ : ℝ} (hB : 0 < B)
    (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, A * (m:ℝ)^d * exp (-(B*m)) < δ := by
  filter_upwards [eventually_poly_lt_exp (A/δ) d hB] with m hm
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  rwa [div_mul_eq_mul_div, div_lt_iff₀' hδ] at hm

theorem eventually_mul_exp_neg_lt (A : ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, A * exp (-(B*m)) < δ := by
  simpa using eventually_poly_mul_exp_neg_lt A 0 hB hδ

theorem eventually_log_lt_linear (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop, log (A*m) < B*m := by
  filter_upwards [eventually_linear_lt_exp |A| hB, eventually_gt_atTop 0] with m hm hp
  by_cases h : A = 0
  · simp only [h, zero_mul, log_zero]
    positivity
  rw [← log_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (log_lt_iff_lt_exp (by positivity)).mpr hm

theorem eventually_pow_mul_exp_neg_lt (A : ℝ) {x B δ : ℝ} (hx : 0 < x)
    (hB : log x < B) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, A * x^m * exp (-(B*m)) < δ := by
  filter_upwards [eventually_mul_exp_neg_lt A (sub_pos.mpr hB) hδ] with m hm
  rwa [show -((B-log x)*m) = m*log x + -(B*m) by ring, exp_add, exp_nat_mul, exp_log hx,
    ← mul_assoc] at hm
end Gap
