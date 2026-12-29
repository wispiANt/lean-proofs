module

public import Myers.ScalarSmall
public import Myers.ScalarTail

@[expose] public section

namespace Myers.K7
open Rect
variable (o : Bool) (s h : ℕ)

theorem small_win {i₀ : ℕ} (hc : Rect.Small o s h i₀)
    {a b : ℚ} (hb : 0 < b) (hba : b ≤ a) (ha : 1 ≤ a) (ha' : a < R s i₀) :
    Good o s h a b := by
  obtain ⟨i,hi⟩ := step_exists s h a
  have hi₀ : i ≤ i₀ := le_of_not_gt fun ht => ha'.not_ge (hi.2.1 _ ht)
  have hi' : i+i ≤ h := by have := hc.1; omega
  have hi1 : 1 ≤ i := by
    by_contra! ht
    have he := hi.2.2 0 (by omega) (by omega)
    simp [R,w_choose] at he
    linarith
  obtain ⟨hR,hI⟩ := hc.2 i hi1 hi₀
  have hri := (hi.2.2 i le_rfl (by omega)).le
  have h2 : 2*a ≤ R s (h-i+1) :=
    (mul_le_mul_of_nonneg_left hri (by norm_num : (0:ℚ) ≤ 2)).trans (by exact_mod_cast hR)
  refine small_test o s h hi1 (by omega) h2 hb.le hba hba hri (hb.trans_le hba) ?_
  rw [U_step o s h hi,slope_step o s h hi,Z_step o s h hi hi hi']
  have ha0 := (hb.trans_le hba).le
  have hs : a*a ≤ (R s i : ℚ)*R s i := mul_self_le_mul_self ha0 hri
  cases o
  · change 2*R s i*R s i ≤ I false s h i at hI
    have he : (2:ℚ)*R s i*R s i ≤ I false s h i := by exact_mod_cast hI
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · change 2*R s i*((h+1-2*i)*R s i+2*C s i) ≤ I true s h i at hI
    have he : (2:ℚ)*R s i*(((h+1-2*i : ℕ) : ℚ)*R s i+2*C s i) ≤ I true s h i := by
      exact_mod_cast hI
    simp only [↓reduceIte,show h+1-i-i=h+1-2*i by omega]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℚ) (h+1-2*i)),
      mul_le_mul_of_nonneg_right hri (Nat.cast_nonneg (α:=ℚ) (C s i))]
end Myers.K7
