module

import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Even and odd extensions of functions on the half line. -/

namespace WindowHomogeneous

open Set

noncomputable def ev (p : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then p x else p (-x)
noncomputable def od (p : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then p x else -p (-x)

variable {p p' : ℝ → ℝ} {B : ℝ}

theorem glue_deriv {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h₀ : f 0 = g 0) (h₁ : f' 0 = g' 0) (x : ℝ) :
    HasDerivAt (fun x => if 0 ≤ x then f x else g x) (if 0 ≤ x then f' x else g' x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [ite_eq_right (not_le.mpr hx)]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)
  · subst hx
    rw [ite_eq_left le_rfl]
    have a : HasDerivWithinAt (fun x => if 0 ≤ x then f x else g x) (f' 0) (Ici 0) 0 :=
      (hf 0).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have b : HasDerivWithinAt (fun x => if 0 ≤ x then f x else g x) (f' 0) (Iic 0) 0 := by
      rw [h₁]
      refine (hg 0).hasDerivWithinAt.congr (fun y hy => ?_) (by simp [h₀])
      by_cases h : 0 ≤ y
      · have : y = 0 := le_antisymm hy h
        simp [this,h₀]
      · exact ite_eq_right h
    have := a.union b
    rwa [union_comm,Iic_union_Ici,hasDerivWithinAt_univ] at this
  · rw [ite_eq_left hx.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_left (le_of_lt hy)

theorem comp_neg (hp : ∀ x, HasDerivAt p (p' x) x) (x : ℝ) :
    HasDerivAt (fun x => p (-x)) (-p' (-x)) x := by
  have := (hp (-x)).scomp x (hasDerivAt_neg x)
  refine this.congr_deriv ?_
  simp

theorem ev_deriv (hp : ∀ x, HasDerivAt p (p' x) x) (h₀ : p' 0 = 0) (x : ℝ) :
    HasDerivAt (ev p) (od p' x) x :=
  glue_deriv hp (comp_neg hp) (by simp) (by simp [h₀]) x

theorem od_deriv (hp : ∀ x, HasDerivAt p (p' x) x) (h₀ : p 0 = 0) (x : ℝ) :
    HasDerivAt (od p) (ev p' x) x := by
  have h (x : ℝ) : HasDerivAt (fun x => -p (-x)) (p' (-x)) x := by
    refine (comp_neg hp x).neg.congr_deriv ?_
    simp
  exact glue_deriv hp h (by simp [h₀]) (by simp) x

theorem ev_abs (h : ∀ x, 0 ≤ x → |p x| ≤ B) (x : ℝ) : |ev p x| ≤ B := by
  unfold ev; split_ifs with hx
  · exact h x hx
  · exact h _ (by linarith)

theorem od_abs (h : ∀ x, 0 ≤ x → |p x| ≤ B) (x : ℝ) : |od p x| ≤ B := by
  unfold od; split_ifs with hx
  · exact h x hx
  · rw [abs_neg]; exact h _ (by linarith)

theorem half_lip (hp : ∀ x, HasDerivAt p (p' x) x) (h : ∀ x, 0 ≤ x → |p' x| ≤ B) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |p x-p y| ≤ B*|x-y| := by
  have := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := B)
    (fun z _ => (hp z).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact h z hz)
    (mem_Ici.mpr hy) (mem_Ici.mpr hx)
  simpa [Real.norm_eq_abs] using this

theorem ev_lip (hp : ∀ x, HasDerivAt p (p' x) x) (h : ∀ x, 0 ≤ x → |p' x| ≤ B) (x y : ℝ) :
    |ev p x-ev p y| ≤ B*|x-y| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 le_rfl)
  have he (x : ℝ) : ev p x = p |x| := by
    unfold ev; split_ifs with hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.mp hx)]
  rw [he,he]
  exact (half_lip hp h (abs_nonneg _) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hB)

theorem od_lip (hp : ∀ x, HasDerivAt p (p' x) x) (h : ∀ x, 0 ≤ x → |p' x| ≤ B) (h₀ : p 0 = 0)
    (x y : ℝ) : |od p x-od p y| ≤ B*|x-y| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 le_rfl)
  have hz {x : ℝ} (hx : 0 ≤ x) : |p x| ≤ B*x := by
    have := half_lip hp h hx le_rfl
    rwa [h₀,sub_zero,sub_zero,abs_of_nonneg hx] at this
  unfold od; split_ifs with hx hy hy
  · exact half_lip hp h hx hy
  · have h₁ := hz hx; have h₂ := hz (x := -y) (by linarith)
    rw [sub_neg_eq_add,abs_of_nonneg (by linarith : 0 ≤ x-y)]
    exact (abs_add_le _ _).trans (by linarith)
  · have h₁ := hz hy; have h₂ := hz (x := -x) (by linarith)
    rw [abs_of_nonpos (by linarith : x-y ≤ 0)]
    rw [← abs_neg,show -(-p (-x)-p y) = p (-x)+p y by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · have := half_lip hp h (x := -x) (y := -y) (by linarith) (by linarith)
    rw [show -p (-x)- -p (-y) = -(p (-x)-p (-y)) by ring,abs_neg]
    refine this.trans (le_of_eq ?_)
    rw [show -x- -y = -(x-y) by ring,abs_neg]

end WindowHomogeneous
