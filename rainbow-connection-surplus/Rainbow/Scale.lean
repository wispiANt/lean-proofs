module

public import Rainbow.Graph

@[expose] public section

namespace Rainbow
open Finset

def t (i : ℕ) := 2^(2^i)
def K (i : ℕ) := t i ^ 10
def rate (i : ℕ) : ℚ := 1 / (t i : ℚ)^3

lemma t_ge (i : ℕ) : 2 ≤ t i := Nat.le_self_pow (by positivity) _
lemma K_ge (i : ℕ) : 1024 ≤ K i := Nat.pow_le_pow_left (t_ge i) 10
lemma K_pos (i : ℕ) : 0 < K i := lt_of_lt_of_le (by decide) (K_ge i)
lemma t_succ (i : ℕ) : t (i+1) = t i ^ 2 := by unfold t; rw [pow_succ, pow_mul]
lemma K_succ (i : ℕ) : K (i+1) = K i ^ 2 := by unfold K; rw [t_succ, ← pow_mul, ← pow_mul]
lemma K_three (i : ℕ) : K (i+3) = K i ^ 8 := by
  rw [K_succ, K_succ, K_succ, ← pow_mul, ← pow_mul]
lemma t_mono {i j : ℕ} (h : i ≤ j) : t i ≤ t j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
lemma K_mono {i j : ℕ} (h : i ≤ j) : K i ≤ K j := Nat.pow_le_pow_left (t_mono h) _
lemma K_grow (i : ℕ) : 2 * K i ≤ K (i+1) := by
  rw [K_succ,sq]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) (K_ge i))
lemma K_large (i : ℕ) : i < K i := by
  exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_two_pow_self (n:=i)).le).trans
    (Nat.le_self_pow (by decide : 10 ≠ 0) (t i)))
lemma rate_bounds (i : ℕ) : 0 ≤ rate i ∧ rate i ≤ 1/2 := by
  have ht : (2:ℚ) ≤ t i := by exact_mod_cast t_ge i
  unfold rate
  constructor
  · exact div_nonneg (by norm_num) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
  exact le_trans (by norm_num : (2:ℚ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) ht _)

lemma rate_anti {i j : ℕ} (h : i ≤ j) : rate j ≤ rate i := by
  have hi : (2:ℚ) ≤ t i := by exact_mod_cast t_ge i
  have hj : (2:ℚ) ≤ t j := by exact_mod_cast t_ge j
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact_mod_cast Nat.pow_le_pow_left (t_mono h) 3

lemma bern (x : ℚ) (hx : 0 ≤ x) (n : ℕ) : 1 + n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hx, show 0 ≤ (n:ℚ)*x^2 by positivity]

lemma half (u : ℕ) (hu : 1 ≤ u) : (1 - 1/(u:ℚ))^u ≤ 1/2 := by
  have h : (1:ℚ) ≤ u := by exact_mod_cast hu
  have hp : (0:ℚ) < u := by linarith
  have hx : 0 ≤ 1/(u:ℚ) := div_nonneg (by norm_num) hp.le
  have hy : 0 ≤ 1 - 1/(u:ℚ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  have a := bern _ hx u
  rw [mul_one_div, div_self hp.ne'] at a
  have b : ((1+1/(u:ℚ))*(1-1/u))^u ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) hy) (by nlinarith [sq_nonneg (1/(u:ℚ))])
  rw [mul_pow] at b
  linarith [mul_le_mul_of_nonneg_right a (pow_nonneg hy u)]

lemma exponent (i : ℕ) : 2^i * 120 ≤ t i ^ 7 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ, t_succ, ← pow_mul, show 2*7 = 7+7 by decide, pow_add]
    have h : 2 ≤ t i ^ 7 := le_trans (by decide) (Nat.pow_le_pow_left (t_ge i) 7)
    nlinarith [Nat.mul_le_mul ih h]

lemma defect_estimate (i : ℕ) : (1-rate i)^(K i) ≤ 1/(K i : ℚ)^12 := by
  have ht := t_ge i
  have hu : 1 ≤ t i ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left ht _)
  have h := half _ hu
  rw [Nat.cast_pow] at h
  have h0 := (rate_bounds i).2
  calc
    _ = ((1-rate i)^(t i ^ 3))^(t i ^ 7) := by rw [← pow_mul, ← pow_add]; rfl
    _ ≤ (1/2 : ℚ)^(t i ^ 7) := pow_le_pow_left₀ (pow_nonneg (by unfold rate at h0; linarith) _) h _
    _ ≤ (1/2 : ℚ)^(2^i*120) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (exponent i)
    _ = _ := by
      rw [one_div_pow]
      unfold K t
      push_cast
      rw [← pow_mul, ← pow_mul]

lemma cross_estimate (i : ℕ) : (2*rate i)^512 ≤ 1/(K i : ℚ)^102 := by
  have ht : (2:ℚ) ≤ t i := by exact_mod_cast t_ge i
  have h : 2*rate i ≤ 1/(t i : ℚ)^2 := by
    unfold rate
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      pow_succ _ 2, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply (pow_le_pow_left₀ (mul_nonneg (by norm_num) (rate_bounds i).1) h 512).trans
  unfold K
  rw [Nat.cast_pow, one_div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, one_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma budget (s : Finset ℕ) : ∑ i ∈ s, (8:ℚ)/K i < 1/2 := by
  let f := fun i => (8:ℚ)/K i
  have pos i : 0 < (K i : ℚ) := by exact_mod_cast K_pos i
  have hf i : 0 ≤ f i := div_nonneg (by norm_num) (pos i).le
  have step i : f i ≤ 2*f i - 2*f (i+1) := by
    have h : 2*f (i+1) ≤ f i := by
      unfold f
      rw [← mul_div_assoc, div_le_div_iff₀ (pos _) (pos _)]
      linarith [show 2 * (K i : ℚ) ≤ K (i+1) by exact_mod_cast K_grow i]
    linarith
  let n := s.sup id + 1
  have sub : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  calc
    _ ≤ ∑ i ∈ range n, f i := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hf i
    _ ≤ ∑ i ∈ range n, (2*f i - 2*f (i+1)) := sum_le_sum fun i _ => step i
    _ = 2*f 0 - 2*f n := by
      have h := sum_range_sub (fun i => 2*f i) n
      simp only [sum_sub_distrib] at h ⊢
      linarith
    _ < 1/2 := by
      have h : f 0 = 8/1024 := by norm_num [f,K,t]
      linarith [hf n]
