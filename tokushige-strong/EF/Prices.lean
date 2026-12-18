module

public import EF.WeightedDeficit
public import EF.RankFour
public import EF.RankHigh
public import EF.LowBounds

@[expose] public section
open Finset
noncomputable section
namespace ThreeWise.Weighted
open General (others scale scale_pos scale_twelve)
variable {n k r m : ℕ} {E : Family n} {G : Fin r → Family n} {K : Fin r → ℕ}
variable {q x c d b a : ℝ}

theorem prices (hq : 0 < q) (hn : m < n) (hm : ∀ i, K i ≤ m)
    (hr : ∀ i, Reflection (G i) (K i)) (hx : 0 ≤ x) (he : (m:ℝ) ≤ x*((n:ℝ)-m))
    (hc : 0 ≤ c) (hlt : c*((r:ℝ)-1) < 1-x/q)
    (pay : ∀ i, 2 ≤ K i → 0 ≤ others G K i →
      gain q (G i) (K i) ≤ c*others G K i*EF.S q n (K i)) :
    Prices q G K := by
  refine ⟨1-x/q,c,hlt,?_,?_⟩
  · intro i
    apply top_lower hq ((hm i).trans_lt hn) hx
    have ha : (K i:ℝ) ≤ m := by exact_mod_cast hm i
    linarith [mul_le_mul_of_nonneg_left ha hx]
  intro i
  have hd : 0 ≤ others G K i := sum_nonneg fun j _ => missing_nonneg _ ((hm j).trans hn.le)
  by_cases h : 2 ≤ K i
  · exact pay i h hd
  rw [no_gain (hr i) (by omega)]
  exact mul_nonneg (mul_nonneg hc hd) (EF.Weighted.S_pos hq _ _).le

theorem pay (hq : 0 < q) (hd : 0 ≤ d) (hc : 0 ≤ c) (lt : q*odds n k < 1)
    (h : (1-q*odds n k)*gain q E k ≤ a*d*(bin n k*q^k))
    (h1 : b*(bin n k*q^k) ≤ EF.S q n k) (h2 : a ≤ c*(1-q*odds n k)*b) :
    gain q E k ≤ c*d*EF.S q n k := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  have hn : 0 ≤ bin n k*q^k := by unfold bin;positivity
  linarith only [h,mul_le_mul_of_nonneg_right h2 (mul_nonneg hd hn),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hc hd) (sub_nonneg.mpr lt.le))]

theorem pay_one (hq : 0 < q) (hd : 0 ≤ d) (hc : 0 ≤ c) (lt : q*odds n k < 1)
    (h : (1-q*odds n k)*gain q E k ≤ a*d*(bin n k*q^k))
    (h2 : a ≤ c*(1-q*odds n k)) :
    gain q E k ≤ c*d*EF.S q n k :=
  pay hq hd hc lt h (b := 1) (by simpa using top_le hq n k) (by simpa)

theorem odds_mono (hk : k ≤ m) (hn : m < n) : odds n k ≤ odds n m := by
  have h : (k:ℝ) ≤ m := by exact_mod_cast hk
  have h' : (m:ℝ) < n := by exact_mod_cast hn
  unfold odds
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end ThreeWise.Weighted
