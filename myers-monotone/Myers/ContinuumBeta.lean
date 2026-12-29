module

public import Myers.ContinuumBase

@[expose] public section

/-! The binomial tail in radius coordinates. Differentiating each term gives
a difference of successive fluxes, so only the first flux remains. -/
noncomputable section
namespace Myers.K7.Limit
open Finset

theorem rt_pow {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) : rt s x ^ s = x :=
  Real.rpow_inv_natCast_pow hx hs.ne'

theorem pow_rt {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) : rt s (x ^ s) = x :=
  Real.pow_rpow_inv_natCast hx hs.ne'

theorem rt_mono (s : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : rt s x ≤ rt s y :=
  Real.rpow_le_rpow hx hy (by positivity)

theorem rt_nonneg (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rt s x :=
  Real.rpow_nonneg hx _

theorem rt_zero {s : ℕ} (hs : 0 < s) : rt s 0 = 0 := Real.zero_rpow (by positivity)

theorem total_pos (s t : ℕ) : 0 < total s t := by
  have := Nat.choose_pos (Nat.le_add_right s t)
  unfold total; positivity

theorem total_swap (s t : ℕ) : total s t = total t s := by
  unfold total
  rw [add_comm t s,← Nat.choose_symm (Nat.le_add_right s t),Nat.add_sub_cancel_left]

theorem beta_zero {s : ℕ} (hs : 0 < s) (t : ℕ) : betaArea s t 0 = 0 := by
  unfold betaArea
  rw [sum_eq_zero,mul_zero]
  intro i hi
  have h := (mem_Icc.mp hi).1
  simp [zero_pow (show i ≠ 0 by omega)]

theorem beta_two (s t : ℕ) : betaArea s t 2 = total s t := by
  unfold betaArea
  rw [sum_eq_single (s+t)]
  · norm_num
  · intro i hi h
    have hi' := (mem_Icc.mp hi).2
    norm_num [zero_pow (show s+t-i ≠ 0 by omega)]
  · simp

private def term (n i : ℕ) (r : ℝ) := (n.choose i : ℝ) * r^i * (2-r)^(n-i)
private def flux (n : ℕ) (r : ℝ) (i : ℕ) :=
  (n.choose i : ℝ) * i * r^(i-1) * (2-r)^(n-i)

private theorem term_deriv (n i : ℕ) (r : ℝ) :
    HasDerivAt (term n i) (flux n r i - flux n r (i+1)) r := by
  have h := (((hasDerivAt_id' r).pow i).const_mul (n.choose i : ℝ)).mul
    (((hasDerivAt_id' r).const_sub 2).pow (n-i))
  have e : ((n.choose (i+1) : ℝ) * ((i+1 : ℕ) : ℝ)) = n.choose i * ((n-i : ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold term flux
  rw [e,Nat.add_sub_cancel,show n-(i+1)=n-i-1 by omega]
  convert h using 1
  simp only [Pi.pow_apply];ring

private theorem beta_unscaled (s t : ℕ) (r : ℝ) : betaArea s t r =
    (∑ i ∈ Ico s (s+t+1), term (s+t) i r) / (s+t).choose s := by
  have e : Icc s (s+t) = Ico s (s+t+1) := by ext; simp
  unfold betaArea total term
  rw [e,mul_comm,← mul_div_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  rw [show 1-r/2=(2-r)/2 by ring,div_pow,div_pow,
    show (2:ℝ)^(s+t) = 2^i * 2^(s+t-i) by rw [← pow_add,show i+(s+t-i)=s+t by omega]]
  field_simp

theorem beta_deriv (s t : ℕ) (r : ℝ) : HasDerivAt (betaArea s t)
    ((s:ℝ)*r^(s-1)*(2-r)^t) r := by
  have hd := HasDerivAt.fun_sum (u := Ico s (s+t+1))
    (A := term (s+t)) (A' := fun i => flux (s+t) r i - flux (s+t) r (i+1))
    (fun i _ => term_deriv (s+t) i r)
  have e : (∑ i ∈ Ico s (s+t+1), (flux (s+t) r i - flux (s+t) r (i+1))) =
      flux (s+t) r s - flux (s+t) r (s+t+1) := by
    simpa only [neg_sub,← sum_neg_distrib] using
      congrArg Neg.neg (sum_Ico_sub (flux (s+t) r) (show s ≤ s+t+1 by omega))
  rw [e] at hd
  rw [show betaArea s t = _ from funext (beta_unscaled s t)]
  convert hd.div_const ((s+t).choose s : ℝ) using 1
  unfold flux
  rw [Nat.choose_eq_zero_of_lt (show s+t < s+t+1 by omega),Nat.cast_zero,zero_mul,zero_mul,
    zero_mul,sub_zero,Nat.add_sub_cancel_left]
  have hp : 0 < ((s+t).choose s : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  field_simp

end Myers.K7.Limit
end
