module

public import Pointwise

@[expose] public section

open Finset
noncomputable section
namespace TwoColours.Binomial

def prob (N d : ℕ) (u : ℝ) := u^d * (1-u)^(N-d) * N.choose d

lemma total (N : ℕ) (u : ℝ) : ∑ d ∈ range (N+1), prob N d u = 1 := by
  unfold prob
  rw [← add_pow]
  simp

lemma nn (N d : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 ≤ prob N d u := by
  have := hu.1
  have := sub_nonneg.mpr hu.2
  unfold prob
  positivity

def speed (N d : ℕ) (u : ℝ) :=
  (d * u^(d-1) * (1-u)^(N-d) -
    u^d * ((N-d:ℕ) * (1-u)^(N-d-1))) * N.choose d

lemma diff (N d : ℕ) (u : ℝ) : HasDerivAt (prob N d) (speed N d u) u := by
  have h := (((hasDerivAt_id' u).pow d).mul (((hasDerivAt_id' u).const_sub 1).pow (N-d))).mul_const
    (N.choose d : ℝ)
  refine h.congr_deriv ?_
  simp only [speed,Pi.pow_apply]
  ring

lemma speed_eq {N d : ℕ} (hd : d ≤ N) (u : ℝ) :
    speed N d u * (u*(1-u)) = (d - N*u) * prob N d u := by
  have he (k : ℕ) (x : ℝ) : k * x^(k-1) * x = k * x^k := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  have h := he (N-d) (1-u)
  rw [Nat.cast_sub hd] at h
  unfold speed prob
  rw [Nat.cast_sub hd]
  linear_combination (1-u)^(N-d) * (N.choose d:ℝ) * (1-u) * he d u -
    u^d * (N.choose d:ℝ) * u * h

lemma speed_sum (N : ℕ) (u : ℝ) : ∑ d ∈ range (N+1), speed N d u = 0 := by
  have h := HasDerivAt.fun_sum (u := range (N+1)) (fun d _ => diff N d u)
  simp only [total] at h
  exact h.unique (hasDerivAt_const _ _)

lemma centered (N : ℕ) (u : ℝ) :
    ∑ d ∈ range (N+1), ((d:ℝ)-N*u)*prob N d u = 0 := by
  rw [sum_congr rfl (g := fun d => speed N d u * (u*(1-u)))
      (fun d hd => (speed_eq (Nat.le_of_lt_succ (mem_range.mp hd)) u).symm),
    ← sum_mul,speed_sum,zero_mul]

lemma variance (N : ℕ) (u : ℝ) :
    ∑ d ∈ range (N+1), ((d:ℝ)-N*u)^2*prob N d u = N*(u*(1-u)) := by
  have h := HasDerivAt.fun_sum (u := range (N+1)) (fun d _ =>
    (((hasDerivAt_id' u).const_mul (N:ℝ)).const_sub (d:ℝ)).mul (diff N d u))
  simp only [Pi.mul_apply,centered] at h
  have hz := h.unique (hasDerivAt_const _ _)
  rw [sum_add_distrib,← mul_sum,total] at hz
  have hm : ∑ d ∈ range (N+1), ((d:ℝ)-N*u)*speed N d u = N := by linarith
  conv_rhs => lhs; rw [← hm]
  rw [sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_assoc _ (speed _ _ _),speed_eq (Nat.le_of_lt_succ (mem_range.mp hd))]
  ring


lemma deviation (N : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∑ d ∈ range (N+1), |(d:ℝ)-N*u| *prob N d u)^2 ≤ N*(u*(1-u)) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (N+1))
    (fun d => |(d:ℝ)-N*u| *Real.sqrt (prob N d u)) (fun d => Real.sqrt (prob N d u))
  simp only [mul_assoc,← sq,Real.sq_sqrt (nn N _ hu),mul_pow,sq_abs,total,variance,mul_one] at h
  exact h

def changeRate (N d : ℕ) (x : ℝ) := speed N d (x^2) * (2*x)

lemma rate_bound (N : ℕ) {x δ : ℝ} (hx : 0 < x) (hδ : x^2 ≤ δ) (hd : δ < 1) :
    ∑ d ∈ range (N+1), max 0 (changeRate N d x) ≤ Real.sqrt (N/(1-δ)) := by
  let u := x^2
  let A := ∑ d ∈ range (N+1), max 0 (changeRate N d x)
  have hu : u < 1 := hδ.trans_lt hd
  have hq := sub_pos.mpr hu
  have h0 : 0 < u := sq_pos_of_pos hx
  have hz : ∑ d ∈ range (N+1), changeRate N d x = 0 := by
    unfold changeRate
    rw [← sum_mul,speed_sum,zero_mul]
  have he : A * (x*(1-u)) = ∑ d ∈ range (N+1), |(d:ℝ)-N*u| *prob N d u := by
    have ha : 2*A = ∑ d ∈ range (N+1), |changeRate N d x| := by
      conv_lhs => rw [← sub_zero (2*A),← hz]
      unfold A
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      rcases le_total 0 (changeRate N d x) with h|h
      · rw [max_eq_right h,abs_of_nonneg h]; ring
      · rw [max_eq_left h,abs_of_nonpos h]; ring
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [← mul_assoc,ha,sum_mul,mul_sum]
    refine sum_congr rfl fun d h => ?_
    rw [← abs_of_nonneg (mul_pos hx hq).le,← abs_mul,changeRate,
      show speed N d (x^2) * (2*x) * (x*(1-u)) =
        2*(speed N d u * (u*(1-u))) by unfold u; ring,
      speed_eq (Nat.le_of_lt_succ (mem_range.mp h)),abs_mul,abs_mul,
      abs_of_nonneg (nn N d ⟨h0.le,hu.le⟩),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := deviation N (show u ∈ Set.Icc (0:ℝ) 1 from ⟨h0.le,hu.le⟩)
  rw [← he,mul_pow,mul_pow,show x^2 = u from rfl] at hh
  have hb : A^2 ≤ (N:ℝ)/(1-u) := by
    rw [le_div_iff₀ hq]
    apply (mul_le_mul_iff_left₀ (mul_pos h0 hq)).mp
    linarith only [hh]
  exact Real.le_sqrt_of_sq_le (hb.trans (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hd) (sub_le_sub_left hδ _)))

end TwoColours.Binomial
