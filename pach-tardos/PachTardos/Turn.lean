module

public import PachTardos.Ratio

@[expose] public section

/-! A direct rank-drop argument. Keeping the slack h² - L avoids
interpolating the earlier coordinates to a constant list. -/
namespace PT.Rank
open Finset

lemma turn_algebra {l z a h k d : ℝ} (hl : 1 < l) (ha : 1 ≤ a) (hah : a ≤ h)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hle : l ≤ a*h)
    (hz : (k+2)*z ≤ (k+1)*l-1) (hb : (k+2)*(1-l*d) ≤ 1+h) :
    z*l + (a+h)*l + a*h < h*h*(l+a+h+a*h*d) := by
  have hl' : 0 < l := by linarith
  have ha' : 0 < a := by linarith
  have hh' : 0 < h := ha'.trans_le hah
  have hle' := mul_le_mul_of_nonneg_right hah hh'.le
  have hh : 1 < h := by
    by_contra! he
    nlinarith
  have hsl := sub_nonneg.mpr (hle.trans hle')
  have h1 : l+1+h ≤ (k+2)*(l+a+h+a*h*d) := by
    have : 1 ≤ k+2 := by linarith
    exact le_trans (by linarith [mul_nonneg (mul_pos ha' hh').le hd])
      (le_mul_of_one_le_left (by positivity) this)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k+2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hz hl'.le,
    mul_le_mul_of_nonneg_left hb (mul_pos ha' hh').le,
    mul_le_mul_of_nonneg_right hle' (show 0 ≤ 1+h by positivity),
    mul_le_mul_of_nonneg_left h1 hsl,mul_pos (mul_pos hl' hh') (sub_pos.mpr hh)]

variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ} {a b : α} {k : ℕ}

lemma total_prior (ha : a ∉ I) (w : α → ℝ) (k : ℕ) :
    total w (insert a I) k = total w I k + w a * prior w I k := by
  cases k with
  | zero => simp [prior]
  | succ k => exact total_insert ha k

theorem turn (ha : a ∉ I) (hb : b ∉ insert a I)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hh : ∀ i ∈ I, w i ≤ w b)
    (ha1 : 1 ≤ w a) (hab : w a ≤ w b) (hk : 2*k+2 ≤ I.card)
    (hle : total w I (k+1) ≤ w a*w b*total w I k) :
    total w (insert b (insert a I)) (k+2) <
      w b*w b*total w (insert b (insert a I)) (k+1) := by
  have h0 := total_pos hw (show k ≤ I.card by omega)
  have h1 := total_pos hw (show k+1 ≤ I.card by omega)
  have hd : 0 ≤ prior w I k := by
    cases k with
    | zero => simp [prior]
    | succ k => exact (total_pos hw (show k ≤ I.card by omega)).le
  obtain ⟨hl,hz⟩ := ratio_bounds hw hh hk
  have he := turn_algebra hl ha1 hab (Nat.cast_nonneg k) (div_nonneg hd h0.le)
    ((div_le_iff₀ h0).mpr hle) hz (back_drop hw hh (ha1.trans hab) hk)
  have he' := mul_lt_mul_of_pos_right he h0
  have hu : layerRatio w I k * total w I k = total w I (k+1) := div_mul_cancel₀ _ h0.ne'
  have hv : layerRatio w I (k+1)*total w I (k+1) = total w I (k+2) := div_mul_cancel₀ _ h1.ne'
  simp only [add_mul,mul_assoc,hu,hv,div_mul_cancel₀ _ h0.ne'] at he'
  rw [total_insert hb,total_insert hb,total_insert ha,total_insert ha,total_prior ha]
  linarith only [he']
end PT.Rank
