module

public import ThreeWise.Ratios
public import ThreeWise.Layers

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n k j b s : ℕ}

/-- Natural subtraction occurs only in the branch with a nonnegative reflected rank. -/
def Reflection (E : Family n) (k : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s →
    (s < k → count E (k+s) ≤ n.choose (k-s-1)) ∧
    (k ≤ s → count E (k+s) = 0)

private theorem norm (hk : 5*k ≤ n) (hp : 2 ≤ k) :
    bin n k * odds n k ≤ (5/18) * (S n k : ℝ) * (1-odds n k) := by
  have h := odds_le hk (by omega)
  have h0 := odds_pos (show k < n by omega) (by omega)
  have h1 : bin n k * (1+4/5*odds n k) ≤ (S n k : ℝ) := by
    have low : bin n k + bin n (k-1) ≤ (S n k : ℝ) := by
      unfold bin S
      norm_cast
      rw [sum_range_succ,show range k = range (k-1+1) by rw [Nat.sub_add_cancel (by omega)],
        sum_range_succ]
      omega
    refine le_trans ?_ low
    have e : bin n k * (k:ℝ) = bin n (k-1) * (n-(k-1:ℕ) : ℕ) := by
      unfold bin
      exact_mod_cast (by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
        Nat.choose_succ_right_eq n (k-1) :
        n.choose k*k = n.choose (k-1)*(n-(k-1)))
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at e
    have ht : 4 ≤ (n:ℝ)-k := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 4+k ≤ n by omega)
    have hh : bin n k * odds n k * (4/5) ≤ bin n (k-1) := by
      unfold odds
      rw [← mul_div_assoc (bin n k) (k:ℝ),div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      linarith only [e,mul_le_mul_of_nonneg_left ht (bin_pos (show k-1 ≤ n by omega)).le]
    linarith only [hh]
  have hs : odds n k ≤ (5/18)*(1+4/5*odds n k)*(1-odds n k) := by
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs (bin_pos (show k ≤ n by omega)).le,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1-odds n k by linarith)]

private theorem extra_upper (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) (hp : 0 < s) (hs : s < k) :
    (count E (k+s) : ℝ) / bin n k ≤
      (11/5)/correction k*(missing F j+missing G b)^3/odds n k^s := by
  have hq := odds_pos (show k < n by omega) (by omega)
  have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
  have hd := missing_nonneg F (show j ≤ n by omega)
  have he := missing_nonneg G (show b ≤ n by omega)
  have hu := extra_layer E F G hc hk hj hb hp hs
  have hu' : (count E (k+s) : ℝ) * (1-(s:ℝ)/k) ≤
      (missing F j+missing G b)^3 * (11/5) * bin n (k+s) := by
    change _ / bin n (k+s) * _ ≤ _ at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (bin_pos (by omega))] at hu
    have HH : missing F j^3 + missing G b^3 ≤ (missing F j + missing G b)^3 := by
      linarith only [mul_nonneg (mul_nonneg hd he) (add_nonneg hd he)]
    linarith only [hu,mul_le_mul_of_nonneg_right HH (bin_pos (show k+s ≤ n by omega)).le]
  have ht := up_ratio hk hs
  have hm := mul_le_mul_of_nonneg_right hu' (mul_pos (pow_pos hq s) cc).le
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (missing F j+missing G b)^3 * (11/5) by positivity)
  have hx : 0 < 1-(s:ℝ)/k :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr (by exact_mod_cast hs))
  have hC := bin_pos (show k ≤ n by omega)
  field_simp
  apply le_of_mul_le_mul_left _ hx
  linarith only [hm,ht']


/-- Rational form of the charge with 2*(10/27) < 3/4. Includes k = 0,1. -/
theorem charge (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) (hr : Reflection E k) (m : ℕ) :
    (∑ i ∈ range m, (count E (k+(i+1)) : ℝ)) ≤
      (10/27) * (missing F j + missing G b) * (S n k : ℝ) := by
  have hd := missing_nonneg F (show j ≤ n by omega)
  have he := missing_nonneg G (show b ≤ n by omega)
  by_cases hp : 2 ≤ k
  · have hq := odds_pos (show k < n by omega) (by omega)
    have hq' := odds_le hk (by omega)
    have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
    have cc' : correction k ≤ 1 := (div_le_one (by linarith : (0:ℝ) < k)).mpr (by linarith)
    have hC := bin_pos (show k ≤ n by omega)
    let d := missing F j + missing G b
    have hdn : 0 ≤ d := add_nonneg hd he
    have geo := geometric_charge (d := d) (R := 4/3) hq hq' cc hdn (by norm_num)
      (by linarith only [cc']) m
    have each (i : ℕ) :
        (count E (k+(i+1)) : ℝ) / bin n k ≤ min (correction k * odds n k^(i+2))
          ((11/5)/correction k*d^3/odds n k^(i+1)) := by
      by_cases hi : i+1 < k
      · refine le_min ((div_le_iff₀ hC).mpr ?_) (extra_upper E F G hc hk hj hb (by omega) hi)
        rw [mul_comm _ (bin n k)]
        exact le_trans (show (count E (k+(i+1)) : ℝ) ≤ bin n (k-(i+1)-1) by
          unfold bin
          exact_mod_cast (hr (i+1) (by omega)).1 hi)
          (down_ratio (by omega) hi (by omega))
      rw [(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero,zero_div]
      exact le_min (by positivity) (by positivity)
    have h0 : 0 < 1-odds n k := by linarith
    have hh := (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := range m) (fun i _ => each i)) h0.le).trans geo
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ hC] at hh
    apply le_of_mul_le_mul_left _ h0
    change _ ≤ _ * (10/27 * d * _)
    linarith only [hh,mul_le_mul_of_nonneg_left (norm hk hp) hdn]
  rw [sum_eq_zero (fun i _ => by
    rw [(hr (i+1) (by omega)).2 (by omega),Nat.cast_zero])]
  positivity

end ThreeWise
