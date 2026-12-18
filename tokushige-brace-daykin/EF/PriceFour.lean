module

public import EF.Prices

@[expose] public section
open Finset
namespace ThreeWise.Weighted
open General (others scale scale_pos scale_twelve)
variable {n r m : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ} {q α R : ℝ}

theorem price_four (H : EF.Weighted.RankData r n m q α R) (hr : 4 ≤ r)
    (hu : EF.UnionBound (∑ j, K j) G) (hs : ∀ i, EF.Right (G i))
    (hm : ∀ i, K i ≤ m) (ref : ∀ i, Reflection (G i) (K i)) : Prices q G K := by
  have hw := H.hw
  have hq : 0 < q := by linarith
  obtain ⟨h1,h2,h3⟩ := H.four hr
  have hl := scale_twelve hr
  have hh := General.eleven hr h1
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := H.hk;omega)
  have hn : m < n := by have := H.hk;omega
  have bound (i) : (scale r-1)*K i ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) (by linarith)).trans h1
  let c := 2.4/(0.875*scale r-2)
  have cp : 0 < c := div_pos (by norm_num) (by linarith)
  have c1 : c*((r:ℝ)-1) < 0.9 := by
    have h := General.scale_bound hr
    unfold General.width at h
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r)] at h
    norm_num at h
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    linarith
  apply prices hq hn hm ref (x := 0.1) (by norm_num) _ cp.le
    (c1.trans_le (by linarith [show 0.1/q ≤ 0.1 from (div_le_iff₀ hq).mpr (by linarith)]))
  · intro i hk hd
    let k := K i
    have kn : k < n := (hm i).trans_lt hn
    have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
    have np : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast kn)
    have km : (k:ℝ) ≤ m := by exact_mod_cast hm i
    have h4 : odds n k ≤ 0.1 := (div_le_iff₀ np).mpr (by
      linarith only [bound i, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (K i))])
    have h5 : q^3*odds n k ≤ 1 := by
      unfold odds
      rw [← mul_div_assoc,div_le_one np]
      linarith only [h3,mul_le_mul_of_nonneg_left km (show 0 ≤ 1+q^3 by positivity)]
    have xp := odds_pos kn (by omega)
    have h6 : (0.875*scale r-1)*(q*odds n k) ≤ 1 := by
      unfold odds
      rw [← mul_div_assoc,← mul_div_assoc,div_le_one np]
      linarith only [h2,mul_le_mul_of_nonneg_left km
        (show 0 ≤ 0.875*scale r*q by have := scale_pos r;positivity),
        mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) k)]
    have lt : q*odds n k < 1 := by
      linarith [mul_le_mul_of_nonneg_right hl (mul_pos hq xp).le,mul_pos hq xp]
    have cc : 0 < correction k := div_pos (sub_pos.mpr kp) (by linarith)
    have ce : correction k ≤ 1 := (div_le_one (by linarith : (0:ℝ) < k)).mpr (by linarith)
    apply pay_one hq hd cp.le lt (cubic hw kn hk (ref i) (control_four hr hu hs bound)
      hd (by norm_num) (by norm_num : (0:ℝ) ≤ 2.4) lt h5 (by linarith) ?_)
    · unfold c
      rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
      linarith only [h6]
    have h7 : q+odds n k ≤ 1.1*q := by linarith
    have h8 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7 3) xp.le
    have h9 : (q+odds n k)^3 * odds n k ≤ 1.331 := by linarith only [h8,h5]
    exact (mul_le_mul h9 (show correction k*10 ≤ 10 by linarith) (by positivity)
      (by norm_num)).trans (by norm_num)
  exact (by linarith [show 11*(m:ℝ) ≤ n by exact_mod_cast hh])
end ThreeWise.Weighted
