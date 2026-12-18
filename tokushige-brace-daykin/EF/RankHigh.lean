module

public import EF.RankData

@[expose] public section
namespace EF.Weighted
variable {q α R : ℝ} {n k : ℕ}

theorem RankData.high (H : RankData 3 n k q α R) (hw : 1.5 ≤ q) :
    6.8*k < (n:ℝ) ∧ q*k < 0.27*((n:ℝ)-k) ∧ (1+q^2)*k < (n:ℝ) := by
  have hq : 0 < q := by linarith
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  have hn : 4*(k:ℝ)+1 ≤ n := by exact_mod_cast (show 4*k < n from H.hn)
  have kp : (0:ℝ) < k := by linarith
  have np : (0:ℝ) < n := by linarith
  have ng : (8:ℝ) ≤ n-2*(k:ℝ)+3 := by linarith
  let X := q^2+3*q+1
  have x0 : 7.75 ≤ X := by unfold X;nlinarith
  have xp : 0 < X := by linarith
  have ax : X*α < 1 := H.small.1.2
  have r4 : R ≤ 4.28 := by
    have h := H.cap (1/7.75) (fun _ => Or.inr (by change 1 ≤ X*_;linarith))
      (by intro;omega) (by norm_num [ThreeWise.General.width])
    norm_num [ThreeWise.General.width] at h
    linarith
  have h0 := H.lower' (le_refl 3) (c := 0.64) (by
    linarith only [r4,ng,mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)-2*k+3 by linarith)])
  have init : 0.64*X*k < (n:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right ax np,mul_le_mul_of_nonneg_left h0 xp.le]
  have dp : 0 < (n:ℝ)-k := by linarith
  let x := (k:ℝ)/(n-k:ℝ)
  have xh : 0 < x := div_pos kp dp
  have xe : x*((n:ℝ)-k) = k := div_mul_cancel₀ _ dp.ne'
  have h1 : x ≤ 0.253 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [init,xe,kp,mul_le_mul_of_nonneg_right x0 kp.le]
  have h2 : q*x ≤ 0.38 := by
    have e : q ≤ 0.38*(0.64*X-1) := by unfold X;nlinarith [sq_nonneg (q-1.5)]
    apply le_of_mul_le_mul_right _ dp
    linarith only [init,mul_le_mul_of_nonneg_right e kp.le,congrArg (fun z => q*z) xe]
  have rv := H.extra (n-k:ℝ) (x^2) x (by linarith) dp (sq_nonneg _)
    (by rw [← mul_pow,xe];nlinarith) xh.le xe.ge (by linarith)
  have h3 : q*x^2/(1-q*x) ≤ 0.16 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [h2,mul_le_mul h2 h1 xh.le (by norm_num)]
  have r1 : R ≤ 1.35 := by
    exact rv.trans ((pow_le_pow_left₀ (add_nonneg zero_le_one
      (div_nonneg (by positivity) (by linarith))) (add_le_add_right h3 1) _).trans (by norm_num))
  have h4 := H.lower (le_refl 3) (c := q-0.17) (by linarith)
  have h5 : (q-0.17)*X*k < q*n := by
    linarith only [mul_lt_mul_of_pos_right ax (mul_pos hq np),mul_le_mul_of_nonneg_left h4 xp.le]
  have h6 : 0.88*X*k < (n:ℝ) := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [h5,mul_le_mul_of_nonneg_right (show 0.88*q ≤ q-0.17 by linarith) (mul_pos xp kp).le]
  have h7 : q ≤ 0.27*(0.88*X-1) := by unfold X;nlinarith [sq_nonneg (q-1.5)]
  have h8 : q*(1+q^2) ≤ (q-0.17)*X := by unfold X;nlinarith
  exact ⟨by linarith only [h6,kp,mul_le_mul_of_nonneg_right x0 kp.le],
    by linarith only [h6,mul_le_mul_of_nonneg_right h7 kp.le],
    lt_of_mul_lt_mul_left (by linarith only [h5,mul_le_mul_of_nonneg_right h8 kp.le]) hq.le⟩
end EF.Weighted
