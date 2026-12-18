module

public import EF.FourTransfer

@[expose] public section
open Finset
noncomputable section
namespace ThreeWise.Weighted
open General (others scale)
variable {n k j b r s : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ} {i : Fin r}

def Control (E : Family n) (k h : ℕ) (B d : ℝ) : Prop :=
  ∀ s, 0 < s → s < k → (count E (k+s) : ℝ) / bin n k ≤
    B/correction k*d^(h+1)/odds n k^s

theorem control_four (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hK : ∀ j, (scale r-1)*K j ≤ (n:ℝ)) :
    Control (G i) (K i) 2 10 (others G K i) := by
  intro s hp hlt
  let k := K i
  let d := others G K i
  have hk : 5*k ≤ n := by have := General.eleven hr (hK i);unfold k;omega
  have hlt' : s < k := hlt
  have hq := odds_pos (show k < n by omega) (by omega)
  have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
  have hd : 0 ≤ d := General.others_nn hr hK G i
  have h := General.extra_layer hr hu hs hK hp hlt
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

theorem control_three (E F H : Family n) (hc : Cross (k+j+b) E F H)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) :
    Control E k 2 (11/5) (missing F j+missing H b) := by
  intro s hp hs
  have hq := odds_pos (show k < n by omega) (by omega)
  have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
  have hd := missing_nonneg F (show j ≤ n by omega)
  have he := missing_nonneg H (show b ≤ n by omega)
  have hu := extra_layer E F H hc hk hj hb hp hs
  have hu' : (count E (k+s) : ℝ) * (1-(s:ℝ)/k) ≤
      (missing F j+missing H b)^3 * (11/5) * bin n (k+s) := by
    change _ / bin n (k+s) * _ ≤ _ at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (bin_pos (by omega))] at hu
    have HH : missing F j^3 + missing H b^3 ≤ (missing F j + missing H b)^3 := by
      linarith only [mul_nonneg (mul_nonneg hd he) (add_nonneg hd he)]
    linarith only [hu,mul_le_mul_of_nonneg_right HH (bin_pos (show k+s ≤ n by omega)).le]
  have ht := up_ratio hk hs
  have hm := mul_le_mul_of_nonneg_right hu' (mul_pos (pow_pos hq s) cc).le
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (missing F j+missing H b)^3 * (11/5) by positivity)
  have hx : 0 < 1-(s:ℝ)/k :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr (by exact_mod_cast hs))
  have hC := bin_pos (show k ≤ n by omega)
  field_simp
  apply le_of_mul_le_mul_left _ hx
  linarith only [hm,ht']


theorem control_high (E F H : Family n) (hc : Cross (k+j+b) E F H)
    (hk : 34*k ≤ 5*n) (hj : 34*j ≤ 5*n) (hb : 34*b ≤ 5*n) :
    Control E k 3 4 (missing F j+missing H b) := by
  intro s hp hs
  have hq := odds_pos (show k < n by omega) (by omega)
  have hkp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hkp) (by linarith)
  have hd := missing_nonneg F (show j ≤ n by omega)
  have he := missing_nonneg H (show b ≤ n by omega)
  have hu := Four.extra_layer E F H hc hk hj hb hp hs
  have hu' : (count E (k+s) : ℝ) ≤ (missing F j+missing H b)^4 * 4 * bin n (k+s) := by
    change _ / bin n (k+s) * _ ≤ _ at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (bin_pos (by omega))] at hu
    have HH : missing F j^4 + missing H b^4 ≤ (missing F j + missing H b)^4 := by
      linarith only [mul_nonneg (mul_nonneg hd he)
        (show 0 ≤ 4*missing F j^2+6*missing F j*missing H b+4*missing H b^2 by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_right HH (bin_pos (show k+s ≤ n by omega)).le]
  have ht := up_ratio (n := n) (by omega) hs
  have hm := mul_le_mul_of_nonneg_right hu' (mul_pos (pow_pos hq s) cc).le
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (missing F j+missing H b)^4 * 4 by positivity)
  have hC := bin_pos (show k ≤ n by omega)
  change (count E (k+s):ℝ) / bin n k ≤ 4/correction k*(missing F j+missing H b)^4/odds n k^s
  field_simp
  linarith only [hm,ht',mul_nonneg (show 0 ≤ (s:ℝ)/k by positivity)
    (show 0 ≤ (missing F j+missing H b)^4*bin n k by positivity)]

theorem three_control {G : Fin 3 → Family n} {K : Fin 3 → ℕ}
    (hu : EF.UnionBound (∑ j, K j) G) (hn : ∀ j, 5*K j ≤ n) (i : Fin 3) :
    Control (G i) (K i) 2 (11/5) (others G K i) ∧
    ((∀ j, 34*K j ≤ 5*n) → Control (G i) (K i) 3 4 (others G K i)) := by
  have e : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  have hc : Cross (K 0+K 1+K 2) (G 0) (G 1) (G 2) := by
    simpa [e,add_assoc] using EF.union_three hu
  have hb : Cross (K 1+K 2+K 0) (G 1) (G 2) (G 0) := by
    rw [show K 1+K 2+K 0 = K 0+K 1+K 2 by omega] ; exact hc.rotate
  have hd : Cross (K 2+K 0+K 1) (G 2) (G 0) (G 1) := by
    rw [show K 2+K 0+K 1 = K 0+K 1+K 2 by omega]; exact hc.rotate.rotate
  have aux (a b c : Fin 3) (h : Cross (K a+K b+K c) (G a) (G b) (G c))
      (eq : others G K a = missing (G b) (K b)+missing (G c) (K c)) :
      Control (G a) (K a) 2 (11/5) (others G K a) ∧
      ((∀ j, 34*K j ≤ 5*n) → Control (G a) (K a) 3 4 (others G K a)) := by
    rw [eq]
    exact ⟨control_three _ _ _ h (hn a) (hn b) (hn c),
      fun he => control_high _ _ _ h (he a) (he b) (he c)⟩
  have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases i with rfl|rfl|rfl
  · exact aux _ _ _ hc (by simp [others,e])
  · exact aux _ _ _ hb (by simp [others,e,add_comm];ring)
  exact aux _ _ _ hd (by simp [others,e];ring)
end ThreeWise.Weighted
