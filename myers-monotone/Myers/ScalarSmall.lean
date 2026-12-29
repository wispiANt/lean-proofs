module

public import Myers.ScalarSteps
public import Myers.ScalarReduce
public import Myers.RectRegion

@[expose] public section

/-! Small a. Compare two averages term by term, without differentiating. -/
namespace Myers.K7
open Rect Finset
variable (o : Bool) (s h : ℕ)

theorem coeff_twice {p : ℕ} {a : ℚ} (ha : 2*a ≤ R s p) :
    2 * coeff o s a p ≤ (w (s+o.toNat) p : ℚ) := by
  cases o
  · change 2 * dl s a p ≤ (w s p : ℚ)
    cases p with
    | zero =>
      have h0 : R s 0 = w s 0 := by rw [R,w_succ,P_zero]
      rw [dl,← h0]
      linarith [min_le_left a (R s 0)]
    | succ p =>
      rw [dl]
      rw [R_sub,Nat.cast_add] at ha
      rcases le_total a (R s p : ℚ) with hl|hl
      · rw [min_eq_left hl]
        linarith [min_le_left a (R s (p+1)),Nat.cast_nonneg (α := ℚ) (w s (p+1))]
      rw [min_eq_right hl]
      linarith [min_le_left a (R s (p+1)),Nat.cast_nonneg (α := ℚ) (R s p)]
  · change 2 * min a (R s p) ≤ (R s p : ℚ)
    linarith [min_le_left a (R s p)]

theorem average {a b c : ℚ} {i : ℕ} (_hi : 1 ≤ i) (hi' : i ≤ h)
    (ha : 2*a ≤ R s (h-i+1)) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ R s i) :
    b*(U o s h c - 2*Z o s h a c) ≤ c*(U o s h b - 2*Z o s h a b) := by
  rw [U,U,Z_symm o s h c,Z_symm o s h b]
  simp only [Z_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hp := mem_range.mp hp
  rw [coeff_top o s (by exact_mod_cast R_mono s (show p ≤ h by omega) :
    (R s p : ℚ) ≤ R s h)]
  by_cases hpi : i ≤ h-p
  · have he : c ≤ R s (h-p) := hc.trans (by exact_mod_cast R_mono s hpi)
    rw [min_eq_left he,min_eq_left (hbc.trans he)]
    exact le_of_eq (by ring)
  have hk := coeff_twice o s (p:=p) (ha.trans
    (by exact_mod_cast R_mono s (show h-i+1 ≤ p by omega)))
  have hm : b*min c (R s (h-p)) ≤ c*min b (R s (h-p)) := by
    rcases le_total b (R s (h-p) : ℚ) with hl|hl
    · rw [min_eq_left hl,mul_comm c b]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hb
    rw [min_eq_right hl]
    exact mul_le_mul hbc (min_le_right _ _) (le_min (hb.trans hbc) (by positivity)) (hb.trans hbc)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hm)]

theorem small_test {a b c : ℚ} {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ h)
    (ha : 2*a ≤ R s (h-i+1)) (hb : 0 ≤ b) (hba : b ≤ a) (hbc : b ≤ c)
    (hc : c ≤ R s i) (hc' : 0 < c)
    (ht : c * slope o s h a ≤ U o s h c - 2*Z o s h a c) :
    Good o s h a b := by
  have hav := average o s h hi hi' ha hb hbc hc
  have hk : b*slope o s h a ≤ U o s h b - 2*Z o s h a b := by
    apply le_of_mul_le_mul_left _ hc'
    linarith [mul_le_mul_of_nonneg_left ht hb]
  have h0 := hb.trans hba
  have hp := props o s h
  refine ⟨0,le_rfl,hb,h0,?_⟩
  rw [F, hp.U_zero,sub_zero,sub_zero,A,A,Z_symm o s h b]
  linarith [hp.U_tan a (a+b) h0 (add_nonneg h0 hb)]
