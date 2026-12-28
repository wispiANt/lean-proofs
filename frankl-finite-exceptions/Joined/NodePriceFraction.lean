module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_fraction (m k K b r L : ℕ) (W : ℝ) (hr : 8 ≤ r) (hb : 1 ≤ b)
    (hK : 0 < K) (hl : L ≤ K) (hm : r*K ≤ 2*m)
    (hw : |(m:ℝ)-r*K| ≤ r*W) (hk : |(k:ℝ)-K| ≤ L) :
    |((b*k-k:ℕ):ℝ)/(m-(k:ℝ))-((b:ℝ)-1)/((r:ℝ)-1)| ≤ 2*b*(W+L)/K := by
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (r:ℝ)*K ≤ 2*m := by exact_mod_cast hm
  have hk' : (k:ℝ) ≤ 2*K := by
    linarith [(abs_le.mp hk).2,show (L:ℝ) ≤ K by exact_mod_cast hl]
  have hd : (K:ℝ) ≤ m-(k:ℝ) := by nlinarith
  have hp : 0 < (m:ℝ)-k := lt_of_lt_of_le (by positivity) hd
  have hq : 0 < (r:ℝ)-1 := by linarith
  have ha : |(r:ℝ)*k-m| ≤ r*(W+L) := by
    rw [show (r:ℝ)*k-m = r*((k:ℝ)-K) - (m-r*(K:ℝ)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,Nat.abs_cast]
    linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) r)]
  rw [Nat.cast_sub (by nlinarith : k ≤ b*k),Nat.cast_mul,div_sub_div _ _ hp.ne' hq.ne',
    show ((b:ℝ)*k-k)*(r-1)-(m-(k:ℝ))*(b-1) = (b-1)*(r*k-(m:ℝ)) by ring,
    abs_div,abs_mul,abs_of_pos (mul_pos hp hq),abs_of_nonneg (sub_nonneg.mpr hb')]
  have h₀ : 0 ≤ W+L := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ha) (by positivity)
  calc
    _ ≤ b*(r*(W+(L:ℝ)))/(K*((r:ℝ)-1)) := by gcongr;linarith
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)-2 by linarith) h₀]

end Window.Pairs
