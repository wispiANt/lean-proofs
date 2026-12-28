module

public import Joined.OverlapTwo
public import Joined.Tree.CurvatureFourier
public import Joined.Window.Defs

@[expose] public section

open Finset Last.Lev WindowSlices Window
open scoped BigOperators

namespace WindowTree

/-- The bounded-product consequence of §2.9, uniform over all
restrictions in a second independent part. -/
theorem curvature_overlap_product_bound {m a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ)+b ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*b) (hcomp₂ : (b : ℝ) ≤ 6*a)
    (f g : Row m → ℝ) (hf : ∀ X ∈ slice m a, |f X| ≤ 1)
    (hg : ∀ Y ∈ slice m b, |g Y| ≤ 1) :
    |𝔼 X ∈ slice m a, f X*(one univ b g X-dis univ b g X)| ≤ 200/((a : ℝ)+b) := by
  let L := 200/((a : ℝ)+b)
  let T := fun X => one (univ : Row m) b g X-dis (univ : Row m) b g X
  have hL : 0 ≤ L := by positivity
  have hsum (j : ℕ) (hjm : j ≤ m) (F : Row m → ℝ)
      (hF : ∀ X ∈ slice m j, |F X| ≤ 1) : ms univ j F ≤ 1 := by
    rw [ms_apply]
    refine (expect_le_expect (g := fun _ => (1 : ℝ)) (fun X hx => ?_)).trans_eq
      (expect_const (powersetCard_nonempty.mpr (by simpa)) 1)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF X hx) 2
  have hm : (a : ℝ)+b ≤ m := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have ham : a ≤ m := by exact_mod_cast (show (a : ℝ) ≤ m by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hbm : b ≤ m := by exact_mod_cast (show (b : ℝ) ≤ m by linarith [Nat.cast_nonneg (α := ℝ) a])
  have ht : ms univ a T ≤ L^2 := by
    have h := overlap_operator_two (I := (univ : Row m)) ha hb (by simpa using hsize) hcomp₁ hcomp₂ g
    exact h.trans (mul_le_of_le_one_right (sq_nonneg L) (hsum b hbm g hg))
  have ht₀ : 0 ≤ ms univ a T := by rw [ms_apply]; exact expect_nonneg fun X _ => sq_nonneg _
  have h := expect_mul_sq_le_sq_mul_sq (slice m a) f T
  change (𝔼 X ∈ slice m a, f X*T X)^2 ≤ ms univ a f * ms univ a T at h
  change |𝔼 X ∈ slice m a, f X*T X| ≤ L
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hL
  rw [sq_abs]
  exact h.trans ((mul_le_mul (hsum a ham f hf) ht ht₀ zero_le_one).trans_eq (one_mul _))


open scoped FourierTransform
open MeasureTheory

/-- Express the difference of the one-overlap and disjoint completions
as a signed measure on two rows. -/
noncomputable def overlapSignedWeight {m : ℕ} (a b : ℕ) (X Y : Row m) : ℝ :=
  (1/((slice m a).card : ℝ)) *
    ((if Y ∈ overlapSlice X b 1 then 1/((overlapSlice X b 1).card : ℝ) else 0) -
      (if Y ∈ overlapSlice X b 0 then 1/((overlapSlice X b 0).card : ℝ) else 0))

theorem overlap_signed_product_identity {m a b : ℕ} (f g : Row m → ℝ) :
    (∑ XY ∈ productSlice m m a b, overlapSignedWeight a b XY.1 XY.2 * f XY.1 * g XY.2) =
      𝔼 X ∈ slice m a, f X*(one univ b g X-dis univ b g X) := by
  have hzero (X : Row m) : overlapSlice X b 0 = ((univ : Row m) \ X).powersetCard b := by
    ext Y
    simp [overlapSlice, slice, mem_powersetCard, subset_sdiff, disjoint_iff_inter_eq_empty,
      inter_comm X Y,and_comm]
  have hone (X : Row m) : one (univ : Row m) b g X = 𝔼 Y ∈ overlapSlice X b 1, g Y := rfl
  simp only [productSlice, sum_product, expect_eq_sum_div_card]
  rw [div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  unfold overlapSignedWeight
  simp only [← mul_assoc]
  have h (Y : Row m) (hY : Y ∈ slice m b) :
      1 / ((slice m a).card : ℝ) *
          ((if Y ∈ overlapSlice X b 1 then 1 / ((overlapSlice X b 1).card : ℝ) else 0) -
            (if Y ∈ overlapSlice X b 0 then 1 / ((overlapSlice X b 0).card : ℝ) else 0)) * f X * g Y =
        ((slice m a).card : ℝ)⁻¹ * f X *
          (((if (X ∩ Y).card = 1 then 1 / ((overlapSlice X b 1).card : ℝ) else 0) -
            (if (X ∩ Y).card = 0 then 1 / ((overlapSlice X b 0).card : ℝ) else 0)) * g Y) := by
    simp only [overlapSlice, mem_filter, hY, true_and, one_div]
    ring
  rw [sum_congr rfl h, ← mul_sum, hone, dis_apply, ← hzero, expect_eq_sum_div_card, expect_eq_sum_div_card]
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_div]
  rw [← sum_filter, ← sum_filter, ← mul_sum, ← mul_sum]
  unfold overlapSlice
  ring


/-- At one pair of ranks, compare the aggregate weight under the
one-overlap and disjoint laws. The slice estimate is used for bounded
products and the Fourier integral restores the test of the sum. -/
theorem curvature_one_overlap_weight {m a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ)+b ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*b) (hcomp₂ : (b : ℝ) ≤ 6*a)
    (f g X Y : Row m → ℝ) (hf : ∀ U ∈ slice m a, |f U| ≤ 1)
    (hg : ∀ V ∈ slice m b, |g V| ≤ 1)
    (h : ℝ → ℂ) (hc : ContDiff ℝ 2 h) (hs : HasCompactSupport h) :
    ‖∑ UV ∈ productSlice m m a b,
      ((overlapSignedWeight a b UV.1 UV.2 * f UV.1 * g UV.2 : ℝ) : ℂ) *
        h (X UV.1 + Y UV.2)‖ ≤
      (800/((a : ℝ)+b))*(∫ t, ‖𝓕 h t‖) := by
  rw [show (800 : ℝ)/((a : ℝ)+b) = 4*(200/((a : ℝ)+b)) by ring]
  apply curvature_fourier_real_products (productSlice m m a b)
    (fun UV => overlapSignedWeight a b UV.1 UV.2 * f UV.1 * g UV.2)
    (fun UV => X UV.1) (fun UV => Y UV.2) h (200/((a : ℝ)+b)) hc hs
  intro F G hF hG
  have he : (∑ UV ∈ productSlice m m a b,
      (overlapSignedWeight a b UV.1 UV.2 * f UV.1 * g UV.2) * F (X UV.1) * G (Y UV.2)) =
    ∑ UV ∈ productSlice m m a b,
      overlapSignedWeight a b UV.1 UV.2 * (f UV.1*F (X UV.1)) * (g UV.2*G (Y UV.2)) :=
    sum_congr rfl (fun _ _ => by ring)
  rw [he, overlap_signed_product_identity (fun U => f U*F (X U)) (fun U => g U*G (Y U))]
  refine curvature_overlap_product_bound ha hb hsize hcomp₁ hcomp₂ _ _ (fun U hU => ?_) (fun U hU => ?_)
  · rw [abs_mul]
    exact (mul_le_mul (hf U hU) (hF (X U)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [abs_mul]
    exact (mul_le_mul (hg U hU) (hG (Y U)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end WindowTree
