module

public import FT.Numeric
public import FT.NumericDefs

@[expose] public section

/-! informal-proof.md §7. Coefficients for the weighted ball. -/

noncomputable section
namespace FT.Numeric
open Real Finset

/-- A derivative-free bound for the excess slots. The larger cap
`P = q^h - 1` works here because the spectral saving is at least `u/2`. -/
private theorem pivot {u y t P : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (hy : 1 ≤ y) (ht : t ≤ y) (hp : t ≤ P) (hP : 3 ≤ P) :
    (1-u/P)*t ≤ P*(1-u/y) := by
  have hP' : 0 < P := by linarith
  have hy' : 0 < y := by linarith
  have h0 : 0 ≤ 1-u/P := sub_nonneg.mpr ((div_le_one hP').mpr (by linarith))
  rcases le_total P y with h | h
  · have he : u/y ≤ u/P := div_le_div_of_nonneg_left hu.le hP' h
    linarith only [mul_le_mul_of_nonneg_left hp h0, mul_le_mul_of_nonneg_right he hP'.le]
  · apply (mul_le_mul_of_nonneg_left ht h0).trans
    have h1 : 0 ≤ P*y - (P+y)*u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hu.le]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) h1]

def coeff (s L : ℝ) := L / ((1-s)*(1-L))

theorem sq_pivot {q u y x v L l R : ℝ} {H h : ℕ}
    (A : Slot q u y H h x v L l) (hq : 2 ≤ q) (hu : 0 < u) (hu' : u ≤ 1/2)
    (hy : 1 < y) (hr : 0 ≤ R) (hl : l^2 ≤ R*(1-u/(q^h-1))*(1-u)*(1-v)) :
    (L/(1-u/y))^2 ≤ R*(q^h-1) := by
  have hy' : 0 < y := by linarith
  have hx := lt_of_lt_of_le (one_div_pos.mpr hy') A.xmin
  have h0 : 0 < 1-u/y := sub_pos.mpr ((div_lt_one hy').mpr (by linarith))
  have hP : 3 ≤ q^h-1 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq h
    have h2 : (2:ℝ)^2 ≤ 2^h := pow_le_pow_right₀ (by norm_num) A.hmin
    linarith
  have htx := A.pair.trans (div_le_self (show 0 ≤ q^h-1 by linarith)
    (by linarith : 1 ≤ q-1))
  have h2 : 0 ≤ 1/x-v := sub_nonneg.mpr ((le_div_iff₀ hx).mpr A.dens_le)
  have h3 : 0 ≤ 1-u/(q^h-1) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have h4 : (1-u/(q^h-1)) * (y/x) * (1-v*x) ≤ (q^h-1)*(1-u/y) := by
    by_cases he : x ≤ 1
    · have ht : u/y ≤ v*x := by
        rw [(A.low he).1]
        simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left A.xmin hu.le
      exact mul_le_mul (le_trans (mul_le_of_le_one_left (by positivity)
        (sub_le_self _ (div_nonneg hu.le (by linarith)))) htx)
        (by linarith) (sub_nonneg.mpr A.dens_le) (by linarith)
    · exact le_trans (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (mul_pos A.pos hx).le))
        (pivot hu hu' hy.le (div_le_self hy'.le (lt_of_not_ge he).le) htx hP)
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < 1-u by linarith) (sub_pos.mpr A.lt))
  rw [← mul_assoc, A.sq]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (show 0 ≤ y-u by linarith)) h2).trans
  rw [show y-u = y*(1-u/y) by field_simp, show 1/x-v = 1/x*(1-v*x) by field_simp]
  convert mul_le_mul_of_nonneg_left h4
    (mul_nonneg (mul_nonneg hr (mul_nonneg (show 0 ≤ 1-u by linarith)
      (sub_nonneg.mpr A.lt.le))) h0.le) using 1 <;> ring

theorem Slot.sq_coeff {q u y x v L l : ℝ} {H h : ℕ}
    (A : Slot q u y H h x v L l) (hq : 2 ≤ q) (hu : 0 < u) (hu' : u ≤ 1/2)
    (hy : 1 < y) (hl : l^2*(q^h)^2 ≤ (1-u/2)*(1-u)*(1-v)) :
    (L/(1-u/y))^2 ≤ (q^h-1)/(q^h)^2 := by
  have hP : 3 ≤ q^h-1 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq h
    have h2 : (2:ℝ)^2 ≤ 2^h := pow_le_pow_right₀ (by norm_num) A.hmin
    linarith
  have hQ : 0 < (q^h)^2 := by have : 0 < q := (by linarith); positivity
  rw [div_eq_inv_mul (q^h-1)]
  apply sq_pivot A hq hu hu' hy (by positivity)
  rw [mul_assoc, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hQ]
  have ht : u/(q^h-1) ≤ u/2 := div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith)
  linarith only [hl, mul_le_mul_of_nonneg_right ht
    (mul_nonneg (show 0 ≤ 1-u by linarith) (sub_nonneg.mpr A.lt.le))]

theorem coeff_bound {s L t : ℝ} (hs : 0 < s ∧ s < 1) (_hl : 0 ≤ L)
    (ht : 0 < t) (ht' : t < 1) (he : L/(1-s) ≤ t) :
    L < t ∧ coeff s L ≤ t/(1-t) := by
  have h := sub_pos.mpr hs.2
  have h1 : L < t := by nlinarith [(div_le_iff₀ h).mp he, hs.1]
  refine ⟨h1, ?_⟩
  rw [coeff, ← div_div]
  exact div_le_div₀ ht.le he (sub_pos.mpr ht') (by linarith)

theorem sq_mono {X Y : ℝ} (hx : 2 ≤ X) (hy : X ≤ Y) :
    (Y-1)/Y^2 ≤ (X-1)/X^2 := by
  have hx' : 0 < X := by linarith
  have hy' : 0 < Y := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ X*Y-X-Y := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hy) h1]

private theorem sq_decay {h : ℕ} (hh : 3 ≤ h) :
    ((2:ℝ)^h-1)/(2^h)^2 ≤ ((1/3)*(3/4)^(h-3))^2 := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have he : (2:ℝ)^3 ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh
    rw [show h+1-3=h-3+1 by omega, pow_succ (2:ℝ) h, pow_succ (3/4:ℝ) (h-3)]
    rw [div_le_iff₀ (by positivity)] at ih ⊢
    linarith only [he, ih]

/-- Starting the geometric estimate at rank three permits a single tail
bound, also when the first exceptional slot has rank two. -/
theorem coeff_global {q s L : ℝ} {h : ℕ} (hq : 2 ≤ q) (hs : 0 < s ∧ s < 1)
    (hl : 0 ≤ L) (hh : 2 ≤ h) (he : (L/(1-s))^2 ≤ (q^h-1)/(q^h)^2) :
    L < 1/2 ∧ coeff s L ≤ 4/5 ∧ (3 ≤ h → coeff s L ≤ (1/2)*(3/4)^(h-3)) := by
  have h2 : (2:ℝ)^2 ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh
  have hb := he.trans (sq_mono (show 2 ≤ (2:ℝ)^h by linarith)
    (pow_le_pow_left₀ (by norm_num) hq _))
  have hc := coeff_bound hs hl (by norm_num : (0:ℝ) < 4/9) (by norm_num)
    (le_of_sq_le_sq ((hb.trans (sq_mono (by norm_num) h2)).trans (by norm_num)) (by norm_num))
  refine ⟨by linarith [hc.1], by linarith [hc.2], fun hh' => ?_⟩
  have ht := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := h-3)
  have hw : 1/3 * (3/4:ℝ)^(h-3) < 1 := by linarith
  apply (coeff_bound hs hl (by positivity) hw (le_of_sq_le_sq (hb.trans (sq_decay hh'))
    (by positivity))).2.trans
  rw [div_le_iff₀ (sub_pos.mpr hw)]
  nlinarith [show 0 < (3/4:ℝ)^(h-3) by positivity]

theorem coeff_sum {ι : Type*} (S : Finset ι) (h : ι → ℕ) (c : ι → ℝ)
    {H : ℕ} (hm : 2*S.card ≤ H+3) (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H < h i + h j)
    (hc : ∀ i ∈ S, c i ≤ 4/5 ∧ (3 ≤ h i → c i ≤ (1/2)*(3/4)^(h i-3)))
    (he : H = 3 → S.card = 3 → ∀ i ∈ S, c i ≤ 2/3) :
    ∑ i ∈ S, c i ≤ 2 := by
  by_cases hs : S.card ≤ 2
  · have ht : (S.card : ℝ) ≤ 2 := by exact_mod_cast hs
    exact (sum_const_le S c (4/5) (fun i hi => (hc i hi).1)).trans (by linarith)
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmin⟩ := exists_min_image S h hne
  by_cases h3 : S.card = 3
  · by_cases he' : H = 3
    · apply (sum_const_le S c _ (he he' h3)).trans
      norm_num [h3]
    apply (sum_except_le S c i hi (hc i hi).1 (b := 1/2) ?_).trans
    · norm_num [h3]
    · intro j hj hji
      have hm' := hmin j hj
      have hp' := hp j hj i hi hji
      apply ((hc j hj).2 (by omega)).trans
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hd := decay S.card (by omega)
  have h4 : 4 ≤ S.card := by omega
  have hbd (j) (hj : j ∈ S) (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ h j) :
      c j ≤ (1/2)*(3/4)^(k-3) := by
    apply ((hc j hj).2 (by omega)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega)) (by norm_num)
  by_cases h5 : h i + 1 < S.card
  · apply (sum_except_le S c i hi (hc i hi).1 (b := (1/2)*(3/4)^(S.card-3)) ?_).trans
    · rw [show S.card-3 = S.card-4+1 by omega, pow_succ]
      linarith only [hd]
    · intro j hj hji
      have hp' := hp j hj i hi hji
      exact hbd j hj _ (by omega) (by omega)
  · apply (sum_const_le S c _ (fun j hj =>
      hbd j hj (S.card-1) (by omega) (by have := hmin j hj; omega))).trans
    rw [show S.card-1-3 = S.card-4 by omega]
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hd
    linarith only [hd, pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
      (n := S.card - 4)]

end FT.Numeric
