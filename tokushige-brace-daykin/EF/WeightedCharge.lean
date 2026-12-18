module

public import EF.LayerControl
public import EF.WeightedGeometric

@[expose] public section
open Finset
noncomputable section
namespace ThreeWise.Weighted
variable {k n h : ℕ} {E : Family n} {q d B C : ℝ}

def gain (q : ℝ) (E : Family n) (k : ℕ) :=
  ∑ i ∈ range n, (count E (k+(i+1)):ℝ)*q^(k+(i+1))

theorem gain_le (hw : 1 ≤ q) (hn : k < n) (hk : 2 ≤ k)
    (hr : Reflection E k) (ctl : Control E k h B d)
    (hd : 0 ≤ d) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (lt : q*odds n k < 1)
    (step : (q*odds n k)^h ≤ odds n k/q)
    (first : (correction k*(odds n k)^2*q)^h * (B/correction k*q/odds n k) ≤ C^(h+1))
    (next : (1+odds n k/q)^(h+1) * (correction k*(odds n k)^2*q*(q*odds n k))^h *
      (B/correction k*q/odds n k/(odds n k/q)) ≤ C^(h+1)) :
    (1-q*odds n k)*gain q E k ≤ C*d*(bin n k*q^k) := by
  have hq : 0 < q := by linarith
  have hp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hp) (by linarith)
  have bp := bin_pos hn.le
  let x := odds n k
  let c := correction k
  have xp : 0 < x := odds_pos hn (by omega)
  have cp : 0 < c := cc
  have sx : x/q ≤ q*x := (div_le_iff₀ hq).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ q^2 by nlinarith) xp.le])
  let e := fun i => (count E (k+(i+1)):ℝ)/bin n k*q^(i+1)
  have he : gain q E k = (∑ i ∈ range n, e i)*(bin n k*q^k) := by
    unfold gain e
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add];field_simp
  rw [he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply EF.Weighted.geometric (h := h) (A := c*x^2*q) (B := (B/c*q/x)*d^(h+1))
    (mul_pos hq xp) lt (div_pos xp hq) sx step (by positivity) (by positivity) (by positivity)
  · rw [← mul_assoc,mul_pow C]
    exact mul_le_mul_of_nonneg_right first (by positivity)
  · rw [mul_div_right_comm,mul_pow C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right next (by positivity)
  · intro i
    unfold e
    by_cases hlt : i+1 < k
    · have h1 : (count E (k+(i+1)):ℝ) ≤ bin n (k-(i+1)-1) := by
        unfold bin
        exact_mod_cast (hr (i+1) (by omega)).1 hlt
      have h2 := h1.trans (down_ratio hn hlt (by omega))
      have h3 : (count E (k+(i+1)):ℝ)/bin n k ≤ c*x^(i+1+1) :=
        (div_le_iff₀ bp).mpr (by rw [mul_comm];exact h2)
      apply (mul_le_mul_of_nonneg_right h3 (pow_nonneg hq.le _)).trans_eq
      rw [mul_pow,pow_succ x,pow_succ x,pow_succ q];ring
    rw [(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero,zero_div,zero_mul]
    positivity
  intro i
  unfold e
  by_cases hlt : i+1 < k
  · apply (mul_le_mul_of_nonneg_right (ctl _ (by omega) hlt) (pow_nonneg hq.le _)).trans_eq
    change B/c*d^(h+1)/x^(i+1)*q^(i+1) = _
    rw [pow_succ x,pow_succ q,div_pow]
    field_simp
  rw [(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero,zero_div,zero_mul]
  positivity
end ThreeWise.Weighted
