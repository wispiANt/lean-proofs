module

public import EF.RankData

@[expose] public section
namespace EF.Weighted
variable {q α R : ℝ} {n k : ℕ}

theorem small_bias_bound {x v : ℝ} (hw : 1 ≤ q) (hu : q ≤ 1.5) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hv : 0 ≤ v) (hv' : v ≤ 1/9) :
    (1+q*v/(1-q*x))^2 ≤ q*(1+v/(1-x))^2 := by
  have hq : 0 < q := by linarith
  have h : q*x ≤ 1/2 := by linarith [mul_le_mul hu hx' hx (by norm_num)]
  have hp : 0 < 1-q*x := by linarith
  have hp' : 0 < 1-x := by linarith
  have b : q/(1-q*x) ≤ 1/(1-x)+3*(q-1) := by
    rw [div_le_iff₀ hp,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hp']
    have e : 1/3 ≤ (1-x)*(1-q*x) := by
      linarith only [mul_le_mul (show 2/3 ≤ 1-x by linarith)
        (show 1/2 ≤ 1-q*x by linarith) (by norm_num) hp'.le]
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hw)]
  have h0 : 0 ≤ v/(1-x) := by positivity
  have h1 : 1+q*v/(1-q*x) ≤ (1+(q-1)/3)*(1+v/(1-x)) := by
    have aux := mul_le_mul_of_nonneg_right b hv
    rw [div_mul_eq_mul_div,add_mul,div_mul_eq_mul_div,one_mul] at aux
    linarith only [aux,mul_nonneg (sub_nonneg.mpr hw) h0,
      mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hw)]
  have h2 : (1+(q-1)/3)^2 ≤ q := by nlinarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h1 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem RankData.low_extra (H : RankData 3 n k q α R) (hu : q ≤ 1.5)
    (hn : 5*(k:ℝ) ≤ n+1) : R ≤ q*(1+3*((k:ℝ)-1)/(16*k)) := by
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  have hp : (0:ℝ) < k := by linarith
  let v := ((k:ℝ)-1)/(16*k)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
  have hv' : v ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := H.extra (4*k) v (1/4) (by linarith) (by positivity) hv
    (by unfold v;field_simp;linarith) (by norm_num) (by linarith) (by linarith)
  apply (h.trans (small_bias_bound H.hw hu (by norm_num) (by norm_num) hv (by linarith))).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith [H.hw])
  rw [mul_div_assoc]
  change _ ≤ 1+3*v
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num]
  nlinarith only [hv,hv',mul_le_mul_of_nonneg_left hv' hv]

theorem RankData.five (H : RankData 3 n k q α R) (hu : q ≤ 1.5) : 5*k ≤ n := by
  by_contra! ht
  have hw := H.hw
  have hq : 0 < q := by linarith
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  have hn : 4*k < n := H.hn
  have hn' : 4*(k:ℝ) < n := by exact_mod_cast hn
  have kp : (0:ℝ) < k := by linarith
  have np : (0:ℝ) < n := by linarith
  have hα := H.small.1.1
  have h : ((k:ℝ)-0.191*n)*((n:ℝ)-2*k+3) < k*(R/q) := by
    rw [← mul_div_assoc,lt_div_iff₀ hq]
    linarith only [H.mean,mul_lt_mul_of_pos_right hα
      (show 0 < (n:ℝ)*q*((n:ℝ)-2*k+3) from mul_pos (by positivity) (by linarith))]
  by_cases h1 : 5*k ≤ n+1
  · have he : 5*(k:ℝ) = n+1 := by exact_mod_cast (show 5*k = n+1 by omega)
    have he' : (n:ℝ) = 5*k-1 := by linarith
    have b := (div_le_iff₀ hq).mpr (by rw [mul_comm];exact H.low_extra hu he.le :
      R ≤ (1+3*((k:ℝ)-1)/(16*k))*q)
    have hb := h.trans_le (mul_le_mul_of_nonneg_left b kp.le)
    rw [he'] at hb
    field_simp at hb
    nlinarith only [hb,sq_nonneg ((k:ℝ)-1.943)]
  have hh : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have le : (n:ℝ)+2 ≤ 5*k := by exact_mod_cast (show n+2 ≤ 5*k by omega)
  have r1 := H.extra (3*k) (1/9) (1/3) (by linarith) (by positivity) (by norm_num)
    (by nlinarith) (by norm_num) (by linarith) (by linarith)
  have r2 := (r1.trans (small_bias_bound hw hu (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)))
  have b : R/q ≤ 49/36 := (div_le_iff₀ hq).mpr (by linarith)
  have hb := h.trans_le (mul_le_mul_of_nonneg_left b kp.le)
  nlinarith only [hb,mul_nonneg (show 0 ≤ 5*(k:ℝ)-n-2 by linarith)
    (show 0 ≤ 191*(n:ℝ)-427*k+191 by linarith),mul_nonneg (sub_nonneg.mpr hh) kp.le,hh]
end EF.Weighted
