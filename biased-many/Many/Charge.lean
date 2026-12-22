module

public import Many.Deficit

@[expose] public section


open Finset
namespace ThreeWise.Weighted
open General
variable {k n r : ℕ} {x w d : ℝ}

theorem cubic_envelope (hx : 0 < x) (hu : x ≤ 1/18) (hd : 0 ≤ d)
    (e : ℕ → ℝ) (h1 : ∀ i, e i ≤ x^2*x^i)
    (h2 : ∀ i, e i ≤ (16*d^3/x)/x^i) (n : ℕ) :
    (1-x)*(∑ i ∈ range n, e i) ≤ 63/25*x*d := by
  apply EF.Weighted.geometric (h := 2) hx (by linarith) hx le_rfl (by nlinarith)
    (by positivity) (by positivity) (by positivity) _ _ e h1 h2 n
  · field_simp
    linarith only [pow_nonneg hx.le 3,mul_nonneg (pow_nonneg hx.le 3) (pow_nonneg hd 3)]
  · have b : (1+x)^3*x ≤ 1 := by
      apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith :
        1+x ≤ (19:ℝ)/18) 3) hu hx.le (by positivity))
      norm_num
    field_simp
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ x^3*d^3 by positivity),
      show 0 ≤ x^3*d^3 by positivity]

theorem extra_sum {E : Family n} (hk : 2 ≤ k) (hn : 5*k ≤ n) (hw : 0 < w) (hw' : w ≤ 1)
    (ho : odds n k ≤ 1/18) (hd : 0 ≤ d) (ref : Reflection E k)
    (ctl : ∀ s, 0 < s → s < k → (count E (k+s):ℝ) / bin n (k+s) * (1/16) ≤ d^3) :
    (1-odds n k)*gain w E k ≤ 63/25*odds n k*d*(bin n k*w^k) := by
  let x := odds n k
  have kn : k < n := by omega
  have xp : 0 < x := odds_pos kn (by omega)
  have bp := bin_pos kn.le
  let e := fun i => (count E (k+(i+1)):ℝ)/bin n k*w^(i+1)
  have he : gain w E k = (∑ i ∈ range n, e i)*(bin n k*w^k) := by
    unfold gain e
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add];field_simp
  have bound (i) : e i ≤ (count E (k+(i+1)):ℝ)/bin n k :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw.le hw')
  rw [he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply cubic_envelope xp ho hd
  · intro i
    apply le_trans (bound i)
    rw [div_le_iff₀ bp]
    by_cases h : i+1 < k
    · have a : (count E (k+(i+1)):ℝ) ≤ bin n (k-(i+1)-1) := by
        unfold bin; exact_mod_cast (ref (i+1) (by omega)).1 h
      rw [Nat.sub_sub] at a
      apply le_trans (a.trans (downward kn (by omega)))
      rw [show i+1+1 = 2+i by omega,pow_add,mul_comm]
    rw [(ref (i+1) (by omega)).2 (by omega),Nat.cast_zero]
    positivity
  · intro i
    apply le_trans (bound i)
    by_cases h : i+1 < k
    · have c := ctl (i+1) (by omega) h
      have bn := bin_pos (show k+(i+1) ≤ n by omega)
      rw [div_mul_eq_mul_div,div_le_iff₀ bn] at c
      have step := upward hn h
      have m := mul_le_mul_of_nonneg_right c (pow_pos xp (i+1)).le
      have l := mul_le_mul_of_nonneg_left step (pow_nonneg hd 3)
      change bin n (k+(i+1))*x^(i+1) ≤ bin n k at step
      rw [pow_succ x] at m
      rw [pow_succ (odds n k)] at l
      unfold x at *
      field_simp
      linarith
    rw [(ref (i+1) (by omega)).2 (by omega),Nat.cast_zero,zero_div]
    positivity
end ThreeWise.Weighted

namespace ThreeWise.Weighted
open General
variable {n r : ℕ} {w : ℝ} {G : Fin r → Family n} {K : Fin r → ℕ}

theorem large_prices (hr : 6 ≤ r) (hw : 0 < w) (hw' : w ≤ 1) (hc : 5 ≤ (2*r-1)*w)
    (hu : EF.UnionBound (∑ j, K j) G) (hs : ∀ j, EF.Right (G j))
    (hk : ∀ j, 16/5*(r:ℝ)*K j < n) (ref : ∀ j, Reflection (G j) (K j)) :
    Prices w G K := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  let a : ℝ := 16/5*r-1
  have ha : 18 ≤ a := by unfold a; linarith
  have ap : 0 < a := by linarith
  have aw : 5 ≤ a*w := by
    apply hc.trans
    exact mul_le_mul_of_nonneg_right (by unfold a; linarith) hw.le
  have hp : 0 < a-1 := by linarith
  have size (i) := eleven hr (hk i)
  have kn (i) : K i < n := by
    have h0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) (hk i)
    have : 0 < n := by exact_mod_cast h0
    have := size i
    omega
  have bound (i) : (K i:ℝ) ≤ 1/a*(n-K i:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ap]
    unfold a
    linarith [hk i]
  refine ⟨4/5,63/25/(a-1),?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    unfold a
    linarith
  · intro i
    apply le_trans _ (top_lower hw (kn i) (by positivity) (bound i))
    apply mul_le_mul_of_nonneg_right _ (EF.Weighted.S_pos hw _ _).le
    field_simp
    linarith
  · intro i
    have dn : 0 ≤ others G K i := sum_nonneg fun j _ => missing_nonneg _ (kn j).le
    by_cases hki : K i < 2
    · rw [no_gain (ref i) hki]
      exact mul_nonneg (by positivity) (EF.Weighted.S_pos hw _ _).le
    have ox : odds n (K i) ≤ 1/a := (div_le_iff₀
      (sub_pos.mpr (by exact_mod_cast kn i : (K i:ℝ) < n))).mpr (bound i)
    have om : odds n (K i) ≤ 1/18 := ox.trans (one_div_le_one_div_of_le (by norm_num) ha)
    have op := odds_pos (kn i) (show 0 < K i by omega)
    have e := extra_sum (show 2 ≤ K i by omega) (show 5*K i ≤ n by have := size i; omega)
      hw hw' om dn (ref i) (fun _ p l => extra_layer hr hu hs hk p l)
    apply le_of_mul_le_mul_left _ (show 0 < 1-odds n (K i) by linarith)
    apply e.trans
    rw [← mul_assoc (1-odds n (K i)),← mul_assoc (1-odds n (K i))]
    have bp := bin_pos (kn i).le
    apply mul_le_mul _ (top_le hw _ _) (by positivity)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) dn)
    apply mul_le_mul_of_nonneg_right _ dn
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have := (le_div_iff₀ ap).mp ox
    linarith
end ThreeWise.Weighted
