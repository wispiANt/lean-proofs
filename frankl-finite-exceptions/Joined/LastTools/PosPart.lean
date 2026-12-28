module

public import Joined.LastTools.SteinPair

@[expose] public section

/-!
# The solution of Stein's equation for the positive part

`posS' - x posS = max x 0 - φ(0)`, `|posS'| ≤ φ(0)` and `posS'` has Lipschitz constant `1/2`.
-/

open Set

namespace LastTools

/-- `1 + y Φ(y)/φ(y)`. -/
noncomputable def dd (y : ℝ) : ℝ := 1 + y * ratio y

lemma hasDerivAt_dd (y : ℝ) : HasDerivAt dd (ratio y + y * dd y) y :=
  (((hasDerivAt_id y).mul (hasDerivAt_ratio y)).const_add 1).congr_deriv (by simp [dd])

lemma dd_nonneg (y : ℝ) : 0 ≤ dd y := ratio_deriv_nonneg y

lemma dd_le_one {y : ℝ} (hy : y ≤ 0) : dd y ≤ 1 := by
  have := mul_nonneg (neg_nonneg.2 hy) (ratio_pos y).le
  unfold dd; linarith

lemma dd_deriv_le {y : ℝ} (hy : y ≤ 0) : |ratio y + y * dd y| ≤ ratio 0 := by
  have h1 := ratio_mono hy
  have h2 := dd_nonneg y
  have h3 := (ratio_pos 0).le
  have h4 : 0 ≤ ratio y + y * dd y := by
    have h := mills_lower (-y)
    rw [Phi_neg, phi_neg] at h
    have e : ratio y + y * dd y = ((1 + (-y) ^ 2) * (1 - (1 - Phi y)) - -y * phi y) / phi y := by
      have := (phi_pos y).ne'
      unfold dd ratio; field_simp; ring
    rw [e]; exact div_nonneg (by linarith) (phi_pos y).le
  rw [abs_of_nonneg h4]
  nlinarith

lemma dd_lip {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) : |dd x - dd y| ≤ ratio 0 * |x - y| :=
  (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := dd)
    (fun u _ => (hasDerivAt_dd u).hasDerivWithinAt) (fun _ hu => dd_deriv_le hu) hy hx

/-- The solution for the test `max x 0`. -/
noncomputable def posS (x : ℝ) : ℝ :=
  if x ≤ 0 then -(phi 0 * ratio x) else -1 + phi 0 * ratio (-x)

/-- Its derivative. -/
noncomputable def posS' (x : ℝ) : ℝ := -(phi 0 * dd (-|x|))

lemma phi_mul_ratio : phi 0 * ratio 0 = 1 / 2 := by
  rw [ratio, Phi_zero]; field_simp [(phi_pos 0).ne']

lemma posS_eq (x : ℝ) : posS' x - x * posS x = max x 0 - phi 0 := by
  unfold posS posS' dd
  rcases le_or_gt x 0 with h | h
  · rw [ite_eq_left h, abs_of_nonpos h, max_eq_right h, neg_neg]; ring
  · rw [ite_eq_right (not_le.2 h), abs_of_pos h, max_eq_left h.le]; ring

lemma hasDerivAt_posS (x : ℝ) : HasDerivAt posS (posS' x) x := by
  have hL : ∀ u, HasDerivAt (fun u => -(phi 0 * ratio u)) (-(phi 0 * dd u)) u := fun u =>
    ((hasDerivAt_ratio u).const_mul (phi 0)).neg
  have hR : ∀ u, HasDerivAt (fun u => -1 + phi 0 * ratio (-u)) (-(phi 0 * dd (-u))) u := fun u =>
    ((((hasDerivAt_ratio (-u)).comp u (hasDerivAt_neg u)).const_mul (phi 0)).const_add
      (-1)).congr_deriv (by unfold dd; ring)
  have eL : ∀ u ≤ 0, posS u = -(phi 0 * ratio u) := fun u hu => ite_eq_left hu
  have eR : ∀ u, 0 ≤ u → posS u = -1 + phi 0 * ratio (-u) := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [eL 0 le_rfl, neg_zero, phi_mul_ratio]; norm_num
    · exact ite_eq_right (not_le.2 hu)
  rcases lt_trichotomy x 0 with h | h | h
  · have := (hL x).congr_of_eventuallyEq (f₁ := posS) (by
      filter_upwards [Iio_mem_nhds h] with u hu using eL u (le_of_lt hu))
    refine this.congr_deriv ?_
    rw [posS', abs_of_neg h, neg_neg]
  · subst h
    have h1 := ((hL 0).hasDerivWithinAt (s := Iic 0)).congr (fun u hu => eL u hu) (eL 0 le_rfl)
    have h2 := ((hR 0).hasDerivWithinAt (s := Ici 0)).congr (fun u hu => eR u hu) (eR 0 le_rfl)
    rw [neg_zero] at h2
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    refine this.congr_deriv ?_
    rw [posS', abs_zero, neg_zero]
  · have := (hR x).congr_of_eventuallyEq (f₁ := posS) (by
      filter_upwards [Ioi_mem_nhds h] with u hu using eR u (le_of_lt hu))
    refine this.congr_deriv ?_
    rw [posS', abs_of_pos h]

lemma abs_posS'_le (x : ℝ) : |posS' x| ≤ 0.4 := by
  have h1 := dd_nonneg (-|x|)
  have h2 := dd_le_one (neg_nonpos.2 (abs_nonneg x))
  have h3 := phi_zero_lt
  have h4 := phi_pos 0
  rw [posS', abs_neg, abs_of_nonneg (mul_nonneg h4.le h1)]
  nlinarith

lemma posS'_lip (x y : ℝ) : |posS' x - posS' y| ≤ 1 / 2 * |x - y| := by
  have h1 := dd_lip (neg_nonpos.2 (abs_nonneg x)) (neg_nonpos.2 (abs_nonneg y))
  have h2 : |(-|x| - -|y|)| ≤ |x - y| := by
    have := abs_abs_sub_abs_le_abs_sub x y
    rwa [show -|x| - -|y| = -(|x| - |y|) by ring, abs_neg]
  have h4 := phi_pos 0
  have h5 := ratio_pos 0
  have e : posS' x - posS' y = -(phi 0 * (dd (-|x|) - dd (-|y|))) := by unfold posS'; ring
  rw [e, abs_neg, abs_mul, abs_of_pos h4]
  calc _ ≤ phi 0 * (ratio 0 * |x - y|) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 h5.le)) h4.le
    _ = _ := by rw [← mul_assoc, phi_mul_ratio]

end LastTools
