module

public import Gram.Norm

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
variable {n m d : ℕ}

lemma family_le (hm : 2 ≤ m) (hn : m ≤ n) (A : Fin n → Mat d)
    (ha : ∀ i, (A i).PosSemidef) :
    q m n * ‖distinct A m‖ ≤ (q m n * C m n) * ‖iid A m‖ := by
  have hu := universal A hn
  rcases (norm_nonneg (iid A m)).eq_or_lt with e|e
  · rw [← e, mul_zero]
    exact hu.trans_eq e.symm
  have h : ‖distinct A m‖ / ‖iid A m‖ ≤ C m n :=
    le_csSup ⟨_,upper hm hn⟩ (show _ ∈ ratios m n from ⟨d,A,ha,rfl⟩)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ e).mp h) (q_range hm hn).1.le

lemma rate_one (hm : 2 ≤ m) (hn : m ≤ n) : 1 ≤ rate m n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine le_min (one_le_rpow hn' (by norm_num)) (one_le_sqrt.mpr ?_)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < ↑(n-m+1 : ℕ)), one_mul]
  exact_mod_cast (show n-m+1 ≤ n by omega)

lemma log_prefactor (hm : 2 ≤ m) (hn : m ≤ n) :
    log (((n:ℝ)+1)/(n-m+1 : ℕ)) ≤ 6 * rate m n := by
  let x := (n:ℝ)^(1/3 : ℝ)
  let y := √((n:ℝ)/(n-m+1 : ℕ))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have hr : (1 : ℝ) ≤ ↑(n-m+1 : ℕ) := by exact_mod_cast (show 1 ≤ n-m+1 by omega)
  have hx : 1 ≤ x := one_le_rpow hn' (by norm_num)
  have hy : 1 ≤ y := (le_min_iff.mp (rate_one hm hn)).2
  have ex : x^3 = n := by
    unfold x
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have ey : y^2 = (n:ℝ)/(n-m+1 : ℕ) := sq_sqrt (by positivity)
  unfold rate
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  apply le_min
  · have hb : ((n:ℝ)+1)/(n-m+1 : ℕ) ≤ (2*x)^3 := by
      refine (div_le_self (by positivity) hr).trans ?_
      rw [mul_pow,ex]; linarith
    refine (log_le_log (by positivity) hb).trans ?_
    rw [Real.log_pow]
    change (↑(3:ℕ) : ℝ) * log (2*x) ≤ 6*x
    push_cast
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 2*x)]
  · have hb : ((n:ℝ)+1)/(n-m+1 : ℕ) ≤ (2*y)^2 := by
      rw [mul_pow,ey, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (log_le_log (by positivity) hb).trans ?_
    rw [Real.log_pow]
    change (↑(2:ℕ) : ℝ) * log (2*y) ≤ 6*y
    push_cast
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 2*y)]

open Transfer Transfer.Unsigned in
lemma large_B (hm : 2 ≤ m) (hn : m ≤ n) (hs : 1024 ≤ √n) :
    loss m n ≤ (36118 + tail) * rate m n := by
  let h := ⌈√n⌉₊
  have hp : 0 < gain n m h m := gain_pos hn
  have hc := mul_pos (q_range hm hn).1 (lt_of_lt_of_le zero_lt_one (range_C hm hn).1)
  have e := (Strings.Unsigned.lower hm hn h).trans
    ((family_le hm hn _ Strings.Unsigned.psd).trans
      (mul_le_mul_of_nonneg_left (Strings.Unsigned.upper hm hn hs) hc.le))
  let r := ((n:ℝ)+1)/(n-m+1 : ℕ)
  have hr : 0 < r := by unfold r; positivity
  have he : (r⁻¹)^3 ≤ q m n * C m n * exp ((36100+tail)*rate m n) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, mul_comm _ (gain n m h m), show r⁻¹ = _ from inv_div _ _]
    exact e
  have hl := log_le_log (by positivity) he
  rw [log_pow, log_inv, Real.log_mul hc.ne' (exp_pos _).ne', log_exp] at hl
  push_cast at hl
  have hlog : log r ≤ 6 * rate m n := log_prefactor hm hn
  unfold loss
  linarith

lemma small_n (hm : 2 ≤ m) (hn : m ≤ n) (hs : √n < 1024) :
    loss m n ≤ 1024^4 * rate m n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (1:ℝ) ≤ n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  have h := (baseline hm hn).2.2
  rw [q, log_div (by linarith : (n.descFactorial m : ℝ) ≠ 0) (by positivity), log_pow] at h
  have he : (n : ℝ) ≤ 1024^2 := by nlinarith [sq_sqrt hp.le, sqrt_nonneg (n:ℝ)]
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (m:ℝ) * log n ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hp])
      (Nat.cast_nonneg m) |>.trans (mul_le_mul_of_nonneg_right hm' hp.le)
  nlinarith [log_nonneg hd, rate_one hm hn]

/-- Uniform (B), for the supremum of ratios of actual expected Gram norms. -/
theorem B : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    0 ≤ loss m n ∧ loss m n ≤ K * rate m n := by
  refine ⟨max (36118+Transfer.Unsigned.tail) (1024^4), by positivity, ?_⟩
  intro m n hm hn
  refine ⟨(baseline hm hn).2.1, ?_⟩
  have he := zero_le_one.trans (rate_one hm hn)
  rcases le_or_gt 1024 (√n) with hs|hs
  · exact (large_B hm hn hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · exact (small_n hm hn hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
end Gram
