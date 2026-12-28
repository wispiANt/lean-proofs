module

public import Mathlib.Tactic
public import Joined.LastTools.SlicePair

@[expose] public section

namespace Location

open Finset LastTools

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A slice's uncentered second moment is its centered variance plus the
square of its mean. -/
theorem slice_score_second_moment (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (hM : M.Nonempty) (c : α → ℝ) :
    let μ := (∑ x ∈ M, c x) / M.card
    smean M k (fun X => (∑ x ∈ X, c x)^2) =
      vfac M k * (∑ x ∈ M, (c x - μ)^2) + ((k : ℝ)*μ)^2 := by
  intro μ
  let v : α → ℝ := fun x => c x - μ
  have hM₀ : (M.card : ℝ) ≠ 0 := by exact_mod_cast hM.card_ne_zero
  have hμ : (M.card : ℝ) * μ = ∑ x ∈ M, c x := by unfold μ; field_simp
  have hv : ∑ x ∈ M, v x = 0 := by
    simp only [v,sum_sub_distrib,sum_const,nsmul_eq_mul,hμ,sub_self]
  have hId : ∀ X ⊆ M, X.card = k →
      (∑ x ∈ X, c x)^2 = (∑ x ∈ X, v x)^2 +
        (2*(k : ℝ)*μ)*(∑ x ∈ X, v x) + ((k : ℝ)*μ)^2 := by
    intro X _ hX
    simp only [v,sum_sub_distrib,sum_const,nsmul_eq_mul,hX]
    ring
  rw [smean_congr hId, smean_add, smean_add, smean_const hk, smean_mul_left,
    smean_linear hk, hv, mul_zero, mul_zero, add_zero, smean_sq' hk hv]

omit [DecidableEq α] in
/-- Removing the mean of a coefficient vector decreases its square sum. -/
theorem centered_square_sum_le (M : Finset α) (c : α → ℝ) :
    ∑ x ∈ M, (c x - (∑ z ∈ M, c z) / M.card)^2 ≤ ∑ x ∈ M, c x^2 := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp
  let μ := (∑ z ∈ M, c z) / (M.card : ℝ)
  have hM₀ : (M.card : ℝ) ≠ 0 := by exact_mod_cast hM.card_ne_zero
  have hμ : (M.card : ℝ) * μ = ∑ x ∈ M, c x := by unfold μ; field_simp
  change ∑ x ∈ M, (c x-μ)^2 ≤ _
  calc
    _ = ∑ x ∈ M, (c x^2 - (2*μ)*c x + μ^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = (∑ x ∈ M, c x^2) - (M.card : ℝ)*μ^2 := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hμ]
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

omit [DecidableEq β] in
/-- At a fixed embedding the mean error depends only on the sample sum over
the retained labels. The conditional variance needs only the square sum of
the coefficient differences. -/
theorem embedding_conditional_score_error (I : Finset α) (k : ℕ)
    (hk : 0 < k) (hI : k < I.card) (R : α ↪ β) (c : α → ℝ) (e : β → ℝ)
    (hc : ∑ x ∈ I, c x = 0) :
    smean I k (fun X => ((∑ x ∈ X, c x) - ∑ y ∈ X.map R, e y)^2) ≤
      ((k : ℝ)/I.card) * (∑ x ∈ I, (c x-e (R x))^2) +
      ((k : ℝ)/I.card)^2 * (∑ y ∈ I.map R, e y)^2 := by
  let w : α → ℝ := fun x => c x - e (R x)
  have hsum (X : Finset α) : (∑ x ∈ X, c x) - ∑ y ∈ X.map R, e y =
      ∑ x ∈ X, w x := by simp only [w, sum_sub_distrib, sum_map]
  simp_rw [hsum]
  rw [slice_score_second_moment I k hI.le (card_pos.mp (by omega)) w]
  have hw : ∑ x ∈ I, w x = -(∑ y ∈ I.map R, e y) := by
    simp only [w, sum_sub_distrib, hc, zero_sub, sum_map]
  have hmean : ((k : ℝ)*((∑ x ∈ I, w x)/I.card))^2 =
      ((k : ℝ)/I.card)^2 * (∑ y ∈ I.map R, e y)^2 := by
    rw [hw, neg_div, mul_neg, neg_sq]
    ring
  rw [hmean]
  apply add_le_add_left
  have hN : (1 : ℝ) < I.card := by exact_mod_cast (show 1 < I.card by omega)
  have hN₀ : (0 : ℝ) < I.card := by linarith
  have hkv : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : vfac I k ≤ (k : ℝ)/I.card := by
    unfold vfac
    rw [div_mul_eq_div_div, div_le_iff₀ (by linarith : 0 < (I.card : ℝ)-1),
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN₀]
    nlinarith only [hkv, mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hkv)]
  exact (mul_le_mul_of_nonneg_left (centered_square_sum_le I w) (vfac_pos hk hI).le).trans
    (mul_le_mul_of_nonneg_right hv (sum_nonneg fun _ _ => sq_nonneg _))

end Location
