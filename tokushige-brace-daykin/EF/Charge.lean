module

public import EF.Transfer

@[expose] public section

/-! Layer charges adapted from ThreeWise.Charge, Geometric and Comparison.
The rational coefficient 11/5 cubed exceeds ten. -/
open Finset
noncomputable section
namespace ThreeWise.General
variable {n r k s : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ} {i : Fin r}

def coeff (r : ℕ) := (11/5)/(scale r-3)

theorem coeff_pos (hr : 4 ≤ r) : 0 < coeff r :=
  div_pos (by norm_num) (by linarith [scale_twelve hr])

theorem coeff_lt (hr : 4 ≤ r) : coeff r * ((r:ℝ)-1) < 9/10 := by
  have h := scale_bound hr
  unfold width at h
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r)] at h
  norm_num at h
  have : (4:ℝ) ≤ r := by exact_mod_cast hr
  unfold coeff
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
  linarith

private theorem normalization (hr : 4 ≤ r) (hk : (scale r-1)*k ≤ (n:ℝ)) (hp : 2 ≤ k) :
    (11/5)*odds n k * bin n k ≤ coeff r * (S n k : ℝ) * (1-odds n k) := by
  have kn := eleven hr hk
  have lt : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hq := odds_pos (show k < n by omega) (by omega)
  have h1 : (scale r-2)*odds n k ≤ 1 := by
    unfold odds
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  have h2 : bin n k ≤ (S n k:ℝ) := by
    unfold bin S
    rw [sum_range_succ]
    exact_mod_cast Nat.le_add_left _ _
  have h3 : 11/5*odds n k ≤ coeff r * (1-odds n k) := by
    unfold coeff
    rw [div_mul_eq_mul_div (11/5) (scale r-3),le_div_iff₀ (by linarith [scale_twelve hr])]
    linarith
  rw [mul_right_comm (coeff r)]
  exact mul_le_mul h3 h2 (by unfold bin;positivity) (by linarith [show 0 < 11/5*odds n k by positivity])

theorem others_nn (hr : 4 ≤ r) (hk : ∀ j, (scale r-1)*K j ≤ (n:ℝ)) (G : Fin r → Family n) (i) :
    0 ≤ others G K i :=
  sum_nonneg fun j _ => missing_nonneg _ (by have := eleven hr (hk j);omega)

private theorem upper (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hK : ∀ j, (scale r-1)*K j ≤ (n:ℝ))
    (hp : 0 < s) (hlt : s < K i) :
    (count (G i) (K i+s):ℝ) / bin n (K i) ≤
      10/correction (K i)*(others G K i)^3/odds n (K i)^s := by
  let k := K i
  let d := others G K i
  have hk : 5*k ≤ n := by have := eleven hr (hK i);unfold k;omega
  have hlt' : s < k := hlt
  have hq := odds_pos (show k < n by omega) (by omega)
  have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
  have hd : 0 ≤ d := others_nn hr hK G i
  have h := extra_layer hr hu hs hK hp hlt
  change (count (G i) (k+s):ℝ) / bin n (k+s) * ((1-(s:ℝ)/k)/10) ≤ d^3 at h
  have hu' : (count (G i) (k+s) : ℝ) * (1-(s:ℝ)/k) ≤ d^3 * 10 * bin n (k+s) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (bin_pos (by omega))] at h
    linarith only [h]
  have ht := up_ratio hk hlt'
  have hm := mul_le_mul_of_nonneg_right hu' (mul_pos (pow_pos hq s) cc).le
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ d^3 * 10 by positivity)
  have hx : 0 < 1-(s:ℝ)/k :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr (by exact_mod_cast hlt'))
  have hC := bin_pos (show k ≤ n by omega)
  change (count (G i) (k+s):ℝ) / bin n k ≤ 10/correction k*d^3/odds n k^s
  field_simp
  apply le_of_mul_le_mul_left _ hx
  linarith only [hm,ht']

private theorem geometric_ten {q : ℝ} {c d R : ℝ} (hq : 0 < q) (hq' : q ≤ 1/4)
    (hc : 0 < c) (hd : 0 ≤ d) (hr : 0 ≤ R) (hr' : c*10 ≤ R^3) (m : ℕ) :
    (1-q) * (∑ i ∈ range m, min (c*q^(i+2)) (10/c*d^3/q^(i+1))) ≤ d*R*q := by
  apply geometric (A := c*q^2) (B := 10/c*d^3/q) hq hq'
    (by positivity) (by positivity) (by positivity)
  · rw [show (c*q^2)^2*(10/c*d^3/q) = c*10*(d^3*q^3) by field_simp]
    exact (mul_le_mul_of_nonneg_right hr' (by positivity)).trans_eq (by ring)
  · intro i
    exact (min_le_left _ _).trans_eq (by rw [pow_add]; ring)
  · intro i
    exact (min_le_right _ _).trans_eq (by rw [pow_succ q,div_mul_eq_div_div_swap])

theorem charge (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hK : ∀ j, (scale r-1)*K j ≤ (n:ℝ))
    (ref : Reflection (G i) (K i)) (m : ℕ) :
    (∑ z ∈ range m, (count (G i) (K i+(z+1)) : ℝ)) ≤
      coeff r * others G K i * (S n (K i) : ℝ) := by
  let k := K i
  let E := G i
  let d := others G K i
  have hk : 5*k ≤ n := by have := eleven hr (hK i);unfold k;omega
  have hdn : 0 ≤ d := others_nn hr hK G i
  have hcp := coeff_pos hr
  change (∑ z ∈ range m, (count E (k+(z+1)):ℝ)) ≤ coeff r * d * (S n k:ℝ)
  change Reflection E k at ref
  by_cases hp : 2 ≤ k
  · have hq := odds_pos (show k < n by omega) (by omega)
    have hq' := odds_le hk (by omega)
    have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
    have cc' : correction k ≤ 1 := (div_le_one (by linarith : (0:ℝ) < k)).mpr (by linarith)
    have hC := bin_pos (show k ≤ n by omega)
    have geo := geometric_ten (d := d) (R := 11/5) hq hq' cc hdn (by norm_num)
      (by linarith only [cc']) m
    have each (i : ℕ) :
        (count E (k+(i+1)) : ℝ) / bin n k ≤ min (correction k * odds n k^(i+2))
          (10/correction k*d^3/odds n k^(i+1)) := by
      by_cases hi : i+1 < k
      · refine le_min ((div_le_iff₀ hC).mpr ?_) (upper hr hu hs hK (by omega) hi)
        rw [mul_comm _ (bin n k)]
        exact le_trans (show (count E (k+(i+1)) : ℝ) ≤ bin n (k-(i+1)-1) by
          unfold bin
          exact_mod_cast (ref (i+1) (by omega)).1 hi)
          (down_ratio (by omega) hi (by omega))
      rw [(ref (i+1) (by omega)).2 (by omega),Nat.cast_zero,zero_div]
      exact le_min (by positivity) (by positivity)
    have h0 : 0 < 1-odds n k := by linarith
    have hh := (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := range m) (fun i _ => each i)) h0.le).trans geo
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ hC] at hh
    apply le_of_mul_le_mul_left _ h0
    change _ ≤ _ * (coeff r * d * _)
    linarith only [hh,mul_le_mul_of_nonneg_left (normalization hr (hK _) hp) hdn]
  rw [sum_eq_zero (fun i _ => by
    rw [(ref (i+1) (by omega)).2 (by omega),Nat.cast_zero])]
  positivity

end ThreeWise.General
