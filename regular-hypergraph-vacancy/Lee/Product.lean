module

public import Lee.Good
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Real Finset

noncomputable def entropy (x : ℝ) := x-1-x*log x

noncomputable def potential (q : ℕ) (D z x : ℝ) :=
  (1-x)/((q : ℝ)+1)*(log z + log D - log (1-x) + 1) + entropy x

lemma entropy_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropy y - entropy x ≤ (x-y)*log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at h
  unfold entropy
  linarith

lemma log_frac {q m : ℕ} {N : ℝ} (hn : 0 < N) (hm : ((q : ℝ)+1)*m ≤ N/2) :
    N * entropy (frac q N m) ≤
      ∑ i ∈ range m, ((q : ℝ)+1)*log (frac q N i) := by
  let f := fun i => N*entropy (frac q N i)
  have hz : f 0 = 0 := by simp [f,entropy,frac]
  calc
    _ = ∑ i ∈ range m, (f (i+1)-f i) := by rw [sum_range_sub,hz,sub_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have ha (j : ℕ) (hj : j ≤ m) : 0 < frac q N j :=
        lt_of_lt_of_le (by norm_num) (frac_bounds hn hm hj).1
      have hi' := mem_range.mp hi
      unfold f
      rw [← mul_sub]
      refine (mul_le_mul_of_nonneg_left
        (entropy_diff (ha i hi'.le) (ha (i+1) hi')) hn.le).trans ?_
      rw [frac_next,sub_sub_cancel,← mul_assoc,mul_div_cancel₀ _ hn.ne']

lemma log_slack {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/2) : -2*s ≤ log (1-s) := by
  have hp : 0 < 1-s := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ hp] at h
  apply le_of_mul_le_mul_right _ hp
  nlinarith

lemma log_factor {q m : ℕ} {N D : ℝ} (hn : 0 < N) (hd : 0 < D)
    (hs : slack q D ≤ 1/2) (hm : ((q : ℝ)+1)*m ≤ N/2) :
    m*(log N + log D - log ((q : ℝ)+1) - 2*slack q D) +
      N*entropy (frac q N m) - (stir m + 1 + log m) ≤
      log (factor (steps q N D m) m) := by
  have hp (i : ℕ) (hi : i ≤ m) : 0 < frac q N i :=
    lt_of_lt_of_le (by norm_num) (frac_bounds hn hm hi).1
  have hu : 0 < 1-slack q D := by linarith
  have hl (j : ℕ) : 0 < steps q N D m j := by
    have := hp (m-j) (Nat.sub_le _ _)
    unfold steps floorEdges
    positivity
  unfold factor
  rw [log_prod (fun j _ => (div_pos (hl _) (by positivity)).ne')]
  have hdiv (j : ℕ) : log (steps q N D m (j+1) / ((j : ℝ)+1)) = _ :=
    log_div (hl (j+1)).ne' (by positivity : (j : ℝ)+1 ≠ 0)
  simp_rw [hdiv]
  rw [sum_sub_distrib]
  refine sub_le_sub ?_ (log_factorial_upper m)
  have he : ∑ j ∈ range m, log (steps q N D m (j+1)) =
      ∑ i ∈ range m, log (floorEdges q N D i) := by
    rw [← sum_range_reflect (fun i => log (floorEdges q N D i)) m]
    apply sum_congr rfl
    intro j _
    unfold steps
    rw [show m-(j+1) = m-1-j by omega]
  rw [he]
  refine (add_le_add le_rfl (log_frac hn hm)).trans ?_
  rw [show (m : ℝ)*(log N + log D - log ((q : ℝ)+1) - 2*slack q D) =
    ∑ _i ∈ range m, (log N + log D - log ((q : ℝ)+1) - 2*slack q D) by simp; ring,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := hp i (mem_range.mp hi).le
  unfold floorEdges
  rw [log_mul (by positivity) hu.ne',log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul hn.ne' hd.ne',log_pow]
  push_cast
  linarith only [log_slack (slack_pos q hd).le hs]

lemma round_charge {q m : ℕ} {N D z u Z₀ : ℝ} (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hz : 0 < z) (hz' : z ≤ Z₀) (hu : 0 < u) (hu' : u ≤ 1/2)
    (hm : (m : ℝ) ≤ N*u/(q+1 : ℝ)) (hm' : N*u/(q+1 : ℝ) ≤ m+1) :
    (N*u/(q+1 : ℝ)-m)*(log z + log D - log u + 1) ≤ Z₀ + log D + log N + 2 := by
  let r := N*u/(q+1 : ℝ)-m
  have hn' : 0 < N := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr hm
  have hr' : r ≤ 1 := by unfold r; linarith
  have ht : r ≤ N*u := by
    refine (sub_le_self _ (Nat.cast_nonneg m)).trans ?_
    exact div_le_self (by positivity) (by simp)
  have hl := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn' hu))
  rw [log_inv,log_mul hn'.ne' hu.ne'] at hl
  have ha := mul_le_mul_of_nonneg_left hl hr
  have hb := mul_le_mul_of_nonneg_right ht (inv_pos.mpr (mul_pos hn' hu)).le
  rw [mul_inv_cancel₀ (mul_pos hn' hu).ne'] at hb
  have hc := mul_le_mul_of_nonneg_left ((log_le_self hz.le).trans hz') hr
  have he := mul_le_of_le_one_left (show 0 ≤ Z₀+log D+log N+1 by
    have := hz.trans_le hz'; have := log_nonneg hd; have := log_nonneg hn; positivity) hr'
  change r * _ ≤ _
  linarith only [ha,hb,hc,he,hr]

lemma round_product {q m : ℕ} {N D z x Z₀ : ℝ} (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hz : 0 < z) (hz' : z ≤ Z₀) (hx : 1/2 ≤ x) (hx' : x < 1)
    (hs : slack q D ≤ 1/2) (hm : (m : ℝ) ≤ N*(1-x)/(q+1 : ℝ))
    (hm' : N*(1-x)/(q+1 : ℝ) ≤ m+1) :
    N*potential q D z x - (2*N*slack q D + Z₀ + log D + 2*log N + 3) ≤
      log (factor (steps q N D m) m) + m*log z := by
  have hn' : 0 < N := by linarith
  have hd' : 0 < D := by linarith
  have hk : 0 < (q : ℝ)+1 := by positivity
  have hu : 0 < 1-x := by linarith
  have hm₁ := (le_div_iff₀ hk).mp hm
  have hm₂ : ((q : ℝ)+1)*m ≤ N/2 := by nlinarith
  have hm₃ : (m : ℝ) ≤ N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
  have hp := frac_bounds hn' hm₂ (le_refl m)
  have hy : x ≤ frac q N m := by
    unfold frac; rw [le_sub_comm,div_le_iff₀ hn']; nlinarith
  have ha : entropy x ≤ entropy (frac q N m) := by
    have he := entropy_diff (by linarith [hp.1] : 0 < frac q N m) (by linarith : 0 < x)
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy)
      (log_nonpos (by linarith [hp.1]) hp.2)]
  have hb : (m : ℝ)*log m ≤ m*(log N+log (1-x)-log ((q : ℝ)+1)) ∧ log m ≤ log N := by
    by_cases h : m = 0
    · simp [h,log_nonneg hn]
    have hm₄ : 0 < (m : ℝ) := by positivity
    have h := log_le_log hm₄ hm
    rw [log_div (by positivity) hk.ne',log_mul hn'.ne' hu.ne'] at h
    exact ⟨mul_le_mul_of_nonneg_left h hm₄.le, log_le_log hm₄ hm₃⟩
  have hc := round_charge hn hd hz hz' hu (by linarith) hm hm'
  have he := log_factor hn' hd' hs hm₂
  unfold stir at he
  have hf := mul_le_mul_of_nonneg_right hm₃ (slack_pos q hd').le
  unfold potential
  rw [mul_add N, ← mul_assoc N, ← mul_div_assoc]
  linarith only [hc,he,hf,hb.1,hb.2,mul_le_mul_of_nonneg_left ha hn'.le]

end Lee
