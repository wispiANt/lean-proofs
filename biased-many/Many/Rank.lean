module

public import Many.Moments

@[expose] public section

open Finset
namespace EF.Weighted
variable {r n k : ℕ} {w : ℝ}

theorem ratio_est (hr : 6 ≤ r) (hw : 0 < w) (hw1 : w ≤ 1)
    {E : Family n} (ref : ThreeWise.Reflection E k) (hn : 2*r*k < n) :
    rel w E k ≤ 1 + 1/(22*((r:ℝ)-1)) := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < 2*r-1 := by linarith
  have hk : k < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hn
  have dp : (0:ℝ) < n-k := sub_pos.mpr (by exact_mod_cast hk)
  let x : ℝ := 1/(2*r-1)
  have xp : 0 < x := by unfold x; positivity
  have lo : 2*(r:ℝ)*k < n := by exact_mod_cast hn
  have cap : (k:ℝ) ≤ x*(n-k:ℝ) := by
    unfold x
    rw [div_mul_eq_mul_div,le_div_iff₀ rp]
    linarith
  have lt : x < 1 := (div_lt_one rp).mpr (by linarith)
  have wl : w*x ≤ x := mul_le_of_le_one_left xp.le hw1
  have b := reflected_ratio hw ref (le_refl k) hk.le
    (show (n:ℝ)-k ≤ n+1-k by linarith) dp (sq_nonneg x)
    (by rw [← mul_pow]; nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) cap 2])
    xp.le cap (wl.trans_lt lt)
  apply b.trans
  apply add_le_add_right
  apply le_trans (b := x^2/(1-x))
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) hw1) (by linarith) (by linarith) (sq_nonneg _)
  have hp : 0 < 22*((r:ℝ)-1) := by linarith
  rw [div_le_div_iff₀ (sub_pos.mpr lt) hp]
  unfold x
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ r-1 by linarith)]

theorem ratio_prod (hr : 6 ≤ r) (hw : 0 < w) (hw1 : w ≤ 1)
    {G : Fin r → Family n} {K : Fin r → ℕ} (ref : ∀ i, ThreeWise.Reflection (G i) (K i))
    (hn : ∀ i, 2*r*K i < n) (i : Fin r) :
    (∏ j ∈ univ.erase i, rel w (G j) (K j)) ≤ 21/20 := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  let x : ℝ := 1/(22*(r-1:ℝ))
  have xp : 0 < x := div_pos (by norm_num) (by linarith)
  have lt : x < 1 := (div_lt_one (by linarith : 0 < 22*(r-1:ℝ))).mpr (by linarith)
  have b := prod_le_prod₀ (s := univ.erase i) (fun j _ => rel_nn hw (G j) (K j))
    (g := fun _ => 1+x) fun j _ => ratio_est hr hw hw1 (ref j) (hn j)
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  apply b.trans
  have low : 21/22 ≤ (1-x)^(r-1) := by
    have l := one_add_mul_le_pow (show -2 ≤ -x by linarith) (r-1)
    rw [Nat.cast_sub (by omega),Nat.cast_one,← sub_eq_add_neg] at l
    have e : ((r:ℝ)-1)*x = 1/22 := by
      have hp : (0:ℝ) < r-1 := by linarith
      unfold x
      field_simp
    linarith
  have hi := pow_le_pow_left₀ (show 0 ≤ (1+x)*(1-x) by
    exact mul_nonneg (by linarith) (by linarith)) (show (1+x)*(1-x) ≤ 1 by nlinarith) (r-1)
  rw [mul_pow,one_pow] at hi
  linarith [mul_le_mul_of_nonneg_left low (pow_nonneg (show 0 ≤ 1+x by positivity) (r-1))]

theorem rank_large (hr : 6 ≤ r) (hw : 0 < w) (hw1 : w ≤ 1) (hc : 5 ≤ (2*r-1)*w)
    {G : Fin r → Family (n+1)} {K : Fin r → ℕ}
    (ref : ∀ i, ThreeWise.Reflection (G i) (K i)) (hn : ∀ i, 2*r*K i < n+1)
    (prod : (∏ j, S w (n+1) (K j)) ≤ N w G)
    (i : Fin r) (hk : 2 ≤ K i) (hs : Right (G i)) (he : (G i).Nonempty)
    (hf : freq w (G i) ≤ 27/100/r) : 16/5*(r:ℝ)*K i < n+1 := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (2:ℝ) ≤ K i := by exact_mod_cast hk
  have size : 2*(r:ℝ)*K i < n+1 := by exact_mod_cast hn i
  have hd : 4*(K i:ℝ) ≤ w*((n+1:ℝ)-K i)-K i := by
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (K i)),
      mul_lt_mul_of_pos_left size hw]
  have kn : 2*K i ≤ n+1 := by exact_mod_cast (show 2*(K i:ℝ) ≤ n+1 by nlinarith)
  have b := master hw i hk kn (by linarith) hs he prod
  have u := ratio_prod hr hw hw1 ref hn i
  by_contra! le
  have z : freq w (G i)*(n+1:ℝ) ≤ 108/125*K i := by
    apply le_trans (mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ n+1 by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  have v : 27/100 ≤ (K i:ℝ)-freq w (G i)*(n+1:ℝ) := by linarith
  linarith only [b,mul_le_mul v hd (by linarith) (by linarith),
    mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (K i)),hp]
end EF.Weighted
