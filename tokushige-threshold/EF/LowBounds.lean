module

public import EF.RankLow

@[expose] public section
namespace EF.Weighted
variable {q α R : ℝ} {n k : ℕ}

theorem RankData.sharp_low (H : RankData 3 n k q α R) (hu : q ≤ 1.5) :
    5*k ≤ n ∧ (1+(q+1/4)^3)*k < (n:ℝ) ∧
    q*((k:ℝ)+2.84*(k-1/3:ℝ)) < (n:ℝ)-k := by
  have hw := H.hw
  have hq : 0 < q := by linarith
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  have kp : (0:ℝ) < k := by linarith
  have hn : 5*(k:ℝ) ≤ n := by exact_mod_cast H.five hu
  have np : (0:ℝ) < n := by linarith
  let v := 1+3*((k:ℝ)-1)/(16*k)
  have vp : 0 ≤ v := add_nonneg zero_le_one (div_nonneg (by linarith) (by positivity))
  have vle : v ≤ 1.2 := by
    unfold v
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith
  have r1 : R ≤ q*v := H.low_extra hu (by linarith)
  let X := q^2+3*q+1
  have xp : 0 < X := by unfold X;positivity
  have ax : X*α < 1 := H.small.1.2
  have hgap : (0:ℝ) < k+1 := by positivity
  let c := 1-v/(3*((k:ℝ)+1))
  have h := H.lower' (le_refl 3) (c := c) (by
    unfold c
    rw [sub_sub_cancel,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r1 (show 0 ≤ 3*((k:ℝ)+1) by positivity),mul_le_mul_of_nonneg_left hn (mul_nonneg hq.le vp)])
  have b : c*X*k < (n:ℝ) := by
    linarith only [mul_lt_mul_of_pos_right ax np,mul_le_mul_of_nonneg_left h xp.le]
  have h13 : 13/15 ≤ c := by
    unfold c
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨H.five hu,?_,?_⟩
  · have e : 1+(q+1/4)^3 ≤ 13/15*X := by
      unfold X
      have h1 := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)
      linarith only [hw,hu,h1,mul_nonneg h1 hq.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (e.trans (mul_le_mul_of_nonneg_right h13 xp.le)) kp.le) b
  have init : (k:ℝ)+2.84*(k-1/3:ℝ)+k ≤ c*5*k := by
    unfold c v
    field_simp
    nlinarith only [sq_nonneg ((k:ℝ)-2.7266),hk]
  have add : 3.84*(q-1) ≤ c*(X-5) := by
    have he : 5*(q-1) ≤ X-5 := by unfold X;nlinarith
    linarith only [hw,mul_le_mul h13 he (by linarith) (by linarith)]
  linarith only [init,b,hw,mul_le_mul_of_nonneg_right add kp.le]
end EF.Weighted

theorem EF.Weighted.RankData.low {q α R : ℝ} {n k : ℕ} (H : EF.Weighted.RankData 3 n k q α R)
    (hu : q ≤ 1.5) : 5*k ≤ n ∧ (1+(q+1/4)^3)*k < (n:ℝ) ∧
    q*((k:ℝ)+2.75*(k-1/3:ℝ)) < (n:ℝ)-k := by
  obtain ⟨a,b,c⟩ := H.sharp_low hu
  have hk : (2:ℝ) ≤ k := by exact_mod_cast H.hk
  refine ⟨a,b,?_⟩
  nlinarith only [c,mul_nonneg (show 0 ≤ q by linarith [H.hw]) (show 0 ≤ (k:ℝ)-1/3 by linarith)]
