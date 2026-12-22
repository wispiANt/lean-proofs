module

public import Many.Bands

@[expose] public section

open Finset Real ThreeWise
namespace EF.Tail
variable {n k r t b s m d : ℕ} {G : Family n} {x w v δ p : ℝ}

theorem geometric (hx : 0 ≤ x) (hl : x < 1) (a n : ℕ) :
    (∑ i ∈ Icc a n, x^i)*(1-x) ≤ x^a := by
  by_cases h : a ≤ n+1
  · suffices (∑ i ∈ Icc a n, x^i)*(1-x) + x^(n+1) = x^a by
      linarith [pow_nonneg hx (n+1)]
    induction n with
    | zero =>
      rcases (by omega : a = 0 ∨ a = 1) with rfl|rfl <;> simp
    | succ n ih =>
      by_cases e : a = n+1+1
      · simp [e]
      rw [sum_Icc_succ_top (by omega),pow_succ x (n+1)]
      linarith [ih (by omega)]
  rw [Icc_eq_empty_of_lt (by omega),sum_empty,zero_mul]
  positivity

theorem exp_bound : exp (7/2) ≤ 34 := by
  have h := add_one_le_exp (-(7/512:ℝ))
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
  have e : exp (7/512) ≤ 512/505 := by linarith
  rw [show (7/2:ℝ) = (256:ℕ)*(7/512:ℝ) by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le e 256).trans (by norm_num)

theorem generating (hw : 0 < w) (hv : w ≤ v) (e : v*(b:ℝ) = 7/3) (d n : ℕ) :
    (∑ s ∈ Icc 1 n, bin (3*b*d/2) (s+d)*w^s) ≤ w/v*(34/v)^d := by
  let z := 3*b*d/2
  have vp := hw.trans_le hv
  have h : (1+v)^z ≤ (34:ℝ)^d := by
    have a : 2*(z:ℝ) ≤ 3*b*(d:ℝ) := by exact_mod_cast (by unfold z;omega : 2*z ≤ 3*b*d)
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le exp_bound d)
    rw [← exp_nat_mul,← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 1+v))
      (Nat.cast_nonneg z),mul_le_mul_of_nonneg_right a vp.le,congrArg (·*(d:ℝ)) e]
  have a : (∑ s ∈ Icc 1 n, bin z (s+d)*v^(s+d)) ≤ (1+v)^z := by
    rw [add_comm,add_pow]
    let f := fun i => v^i*1^(z-i)*(z.choose i:ℝ)
    have aux : (∑ s ∈ Icc 1 n, bin z (s+d)*v^(s+d)) =
        ∑ i ∈ ((Icc 1 n).image (·+d) ∩ range (z+1)), f i := by
      rw [← filter_mem_eq_inter,sum_filter,sum_image (by intro x _ y _ e; exact Nat.add_right_cancel e)]
      refine sum_congr rfl fun s _ => ?_
      by_cases l : s+d ≤ z
      · simp [f,bin,mem_range.mpr (Nat.lt_succ_of_le l),mul_comm]
      · simp [f,bin,Nat.choose_eq_zero_of_lt (not_le.mp l)]
    rw [aux]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros;positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.trans h) (by positivity : 0 ≤ w/v))
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  have l : w^s*v ≤ w*v^s := by
    cases s with
    | zero => simp at hs
    | succ s =>
      rw [pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hv s) (mul_pos hw vp).le]
  rw [pow_add,div_mul_eq_mul_div,le_div_iff₀ vp]
  unfold bin
  linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ (z.choose (s+d):ℝ)*v^d by positivity)]

theorem wide (hw : 0 < w) (hwq : w ≤ 2*(1-p)) (hδ : 0 ≤ δ)
    (bb : 2 ≤ b) (bc : (b:ℝ)*(1-p) ≤ 7/6) (bd : ((b:ℝ)-1)*(1-p) ≤ 2*δ)
    (rq : 5 ≤ (r:ℝ)*(1-p)) (hx : 0 ≤ x) (xr : 18*r*x ≤ 1)
    (h : ∀ s, 0 < s → N G m (k+s) ≤
       ∑ d ∈ Icc 1 k, bin (3*b*d/2) (s+d)*(bin m k*x^d)) :
    (∑ s ∈ Icc 1 n, N G m (k+s)*w^s) ≤ 7/8*δ*bin m k := by
  have bp : (2:ℝ) ≤ b := by exact_mod_cast bb
  let v := 7/3/(b:ℝ)
  have vp : 0 < v := by unfold v; positivity
  have e : v*b = 7/3 := div_mul_cancel₀ _ (by positivity)
  have hv : w ≤ v := by
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < b)
    nlinarith
  have u : w/v ≤ 7/2*δ := by
    rw [div_le_iff₀ vp]
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < b)
    linarith only [hδ,congrArg (δ*·) e,mul_le_mul_of_nonneg_right hwq (Nat.cast_nonneg b),bd,
      mul_nonneg (sub_nonneg.mpr bp) (by linarith : 0 ≤ 1-p)]
  have z : 34/v*x ≤ 1/5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ vp]
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < 1-p)
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < b)
    have l := mul_le_mul_of_nonneg_left rq hx
    have g := mul_le_mul_of_nonneg_right xr (by linarith : 0 ≤ 1-p)
    linarith only [mul_le_mul_of_nonneg_left bc hx,l,g,
      congrArg (·*(1-p)) e,show 0 < 1-p by linarith]
  have bn : 0 ≤ bin m k := Nat.cast_nonneg _
  refine le_trans (sum_le_sum (s := Icc 1 n) (fun s hs =>
    mul_le_mul_of_nonneg_right (h s (mem_Icc.mp hs).1) (pow_nonneg hw.le s))) ?_
  simp_rw [sum_mul]
  rw [sum_comm]
  have aux : (∑ d ∈ Icc 1 k, (1/5:ℝ)^d) ≤ 1/4 := by
    have a := geometric (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) 1 k
    rw [pow_one] at a
    linarith
  have j := mul_le_mul_of_nonneg_left aux (show 0 ≤ 7/2*δ*bin m k by positivity)
  rw [show (7:ℝ)/8*δ*bin m k = 7/2*δ*bin m k*(1/4) by ring]
  refine le_trans ?_ j
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  have a := mul_le_mul_of_nonneg_right (generating hw hv e d n)
    (show 0 ≤ bin m k*x^d by positivity)
  rw [sum_mul] at a
  simp_rw [mul_right_comm _ (bin m k*x^d)]
  apply a.trans
  have g := mul_le_mul u (pow_le_pow_left₀ (by positivity) z d) (by positivity) (by positivity)
  rw [mul_pow] at g
  linarith only [mul_le_mul_of_nonneg_right g bn]
end EF.Tail
