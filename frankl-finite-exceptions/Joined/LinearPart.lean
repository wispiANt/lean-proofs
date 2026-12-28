module

public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

universe u v w

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

variable {α : Type u} [decAlpha : DecidableEq α]

/-- Difference of conditional means given presence or absence of a label. -/
noncomputable def bitDifference (M : Finset α) (k : ℕ) (f : Finset α → ℝ) (i : α) : ℝ :=
  let p := (k : ℝ) / M.card
  smean M k (fun X => if i ∈ X then f X else 0) / p -
    smean M k (fun X => if i ∉ X then f X else 0) / (1 - p)

/-- Centred coefficient of the degree-one projection. -/
noncomputable def bitCoeff (M : Finset α) (k : ℕ) (f : Finset α → ℝ) (i : α) : ℝ :=
  (1 - 1 / (M.card : ℝ)) * bitDifference M k f i

theorem bit_formula_aux {M : Finset α} {k : ℕ} (hk : 0 < k) (hM : k < M.card)
    (f : Finset α → ℝ) (i : α) :
    let p := (k : ℝ) / M.card
    p * (1 - p) * bitDifference M k f i =
      smean M k (fun X => if i ∈ X then f X else 0) - p * smean M k f := by
  dsimp
  let p : ℝ := (k : ℝ) / M.card
  have hp : 0 < p := div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (by omega : 0 < M.card))
  have hp' : p < 1 := by
    have hcard : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
    exact (div_lt_one hcard).mpr (by exact_mod_cast hM)
  have hc : smean M k (fun X => if i ∉ X then f X else 0) =
      smean M k f - smean M k (fun X => if i ∈ X then f X else 0) := by
    rw [← smean_sub]
    apply smean_congr
    intro X _ _
    by_cases h : i ∈ X <;> simp [h]
  change p * (1 - p) * bitDifference M k f i = _
  unfold bitDifference
  rw [hc]
  change p * (1 - p) * (_ / p - (_ - _) / (1 - p)) = _ - p * _
  field_simp [hp.ne', (sub_pos.mpr hp').ne']
  ring

theorem bit_sum {M : Finset α} {k : ℕ} (f : Finset α → ℝ) :
    (∑ i ∈ M, smean M k (fun X => if i ∈ X then f X else 0)) =
      (k : ℝ) * smean M k f := by
  rw [← smean_sum, ← smean_mul_left]
  apply smean_congr
  intro X hX hcard
  rw [← sum_filter]
  have h : M.filter (· ∈ X) = X := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨hX hi, hi⟩⟩
  rw [h, sum_const, nsmul_eq_mul, hcard]

/-- The conditional differences in paper 2.5 sum to zero. -/
theorem bit_difference_centred {M : Finset α} {k : ℕ} (hk : 0 < k) (hM : k < M.card)
    (f : Finset α → ℝ) : ∑ i ∈ M, bitDifference M k f i = 0 := by
  let p : ℝ := (k : ℝ) / M.card
  have hcard : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have hp : 0 < p := div_pos (by exact_mod_cast hk)
    (by exact_mod_cast (by omega : 0 < M.card))
  have hp' : p < 1 := (div_lt_one hcard).mpr (by exact_mod_cast hM)
  have hsum := sum_congr (s₁ := M) rfl (fun i _ => bit_formula_aux hk hM f i)
  change ∑ i ∈ M, p * (1 - p) * bitDifference M k f i = _ at hsum
  rw [← mul_sum, sum_sub_distrib, bit_sum, sum_const, nsmul_eq_mul] at hsum
  have hpM : (M.card : ℝ) * p = k := by unfold p; field_simp
  rw [← mul_assoc, hpM, sub_self] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (mul_pos hp (sub_pos.mpr hp')).ne'

/-- Pairing with a centred linear statistic, in terms of the conditional differences. -/
theorem bit_projection_pairing {M : Finset α} {k : ℕ} (hk : 0 < k) (hM : k < M.card)
    (f : Finset α → ℝ) {w : α → ℝ} (hw : ∑ i ∈ M, w i = 0) :
    let p := (k : ℝ) / M.card
    smean M k (fun X => f X * ∑ i ∈ X, w i) =
      p * (1 - p) * ∑ i ∈ M, bitDifference M k f i * w i := by
  dsimp
  let p : ℝ := (k : ℝ) / M.card
  have hpoint : ∀ X ⊆ M, X.card = k →
      f X * ∑ i ∈ X, w i =
        ∑ i ∈ M, (if i ∈ X then f X else 0) * w i := by
    intro X hX _
    rw [mul_sum]
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    have he : M.filter (· ∈ X) = X := by
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨hX hi, hi⟩⟩
    rw [he]
  rw [smean_congr hpoint, smean_sum]
  have hμ : ∑ i ∈ M, (smean M k (fun X => if i ∈ X then f X else 0) -
      p * smean M k f) * w i =
      ∑ i ∈ M, smean M k (fun X => if i ∈ X then f X else 0) * w i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hw, mul_zero, sub_zero]
  calc
    _ = ∑ i ∈ M, smean M k (fun X => if i ∈ X then f X else 0) * w i := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [mul_comm _ (w i)]
      exact smean_mul_left k (w i) _
    _ = _ := by
      rw [← hμ, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, bit_formula_aux hk hM f i]

/-- The conditional score is characterized by orthogonality to centred linear statistics. -/
theorem bit_projection_orthogonal {M : Finset α} {k : ℕ} (hk : 0 < k) (hM : k < M.card)
    (f : Finset α → ℝ) {w : α → ℝ} (hw : ∑ i ∈ M, w i = 0) :
    smean M k (fun X => f X * ∑ i ∈ X, w i) =
      smean M k (fun X => (∑ i ∈ X, bitCoeff M k f i) * ∑ i ∈ X, w i) := by
  have hpair := bit_projection_pairing hk hM f hw
  have hc : ∑ i ∈ M, bitCoeff M k f i = 0 := by
    unfold bitCoeff
    rw [← mul_sum, bit_difference_centred hk hM f, mul_zero]
  rw [hpair, smean_mul hM.le hc w]
  have hcard : (1 : ℝ) < M.card := by exact_mod_cast (by omega : 1 < M.card)
  simp only [bitCoeff, mul_assoc, ← mul_sum]
  field_simp

/-- The projection variance is bounded by the variance of the original function. -/
theorem bit_projection_variance {M : Finset α} {k : ℕ} (hk : 0 < k) (hM : k < M.card)
    (f : Finset α → ℝ) :
    let p := (k : ℝ) / M.card
    p * (1 - p) * ((M.card : ℝ) / (M.card - 1)) * ∑ i ∈ M, bitCoeff M k f i ^ 2 ≤
      smean M k (fun X => (f X - smean M k f) ^ 2) := by
  dsimp
  let μ := smean M k f
  let c := bitCoeff M k f
  let z (X : Finset α) := ∑ i ∈ X, c i
  have hc : ∑ i ∈ M, c i = 0 := by
    simp only [c, bitCoeff, ← mul_sum, bit_difference_centred hk hM f, mul_zero]
  have hz : smean M k z = 0 := by
    unfold z
    rw [smean_linear hM.le, hc, mul_zero]
  have hpair : smean M k (fun X => f X * z X) = smean M k (fun X => z X ^ 2) := by
    simpa only [sq] using bit_projection_orthogonal hk hM f hc
  have hdiff : smean M k (fun X => (f X - μ - z X) ^ 2) =
      smean M k (fun X => (f X - μ) ^ 2) - smean M k (fun X => z X ^ 2) := by
    have hpoint (X : Finset α) : (f X - μ - z X) ^ 2 =
        (f X - μ) ^ 2 + z X ^ 2 - 2 * (f X * z X - μ * z X) := by ring
    simp only [hpoint, smean_sub, smean_add, smean_mul_left, hpair, hz, mul_zero, sub_zero]
    ring
  have hnonneg : 0 ≤ smean M k (fun X => (f X - μ - z X) ^ 2) :=
    smean_nonneg (fun X _ _ => sq_nonneg _)
  rw [hdiff] at hnonneg
  refine le_trans ?_ (sub_nonneg.mp hnonneg)
  rw [show (fun X => z X ^ 2) = (fun X => (∑ i ∈ X, c i) * ∑ i ∈ X, c i) by
    funext X; exact sq _,
    smean_mul hM.le hc c]
  have hm : (1 : ℝ) < M.card := by exact_mod_cast (by omega : 1 < M.card)
  have hM0 : (0 : ℝ) < M.card := by linarith
  have hm1 : (M.card : ℝ) - 1 ≠ 0 := by linarith
  simp only [← sq]
  change _ * (∑ i ∈ M, c i ^ 2) ≤ _ * (∑ i ∈ M, c i ^ 2)
  apply mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_of_eq
  field_simp

/-- Uniform bound for the mean square of the conditional differences in paper 2.5. -/
theorem bit_projection_l2 {M : Finset α} {k : ℕ} (hk : 0 < k) (hhalf : k + k ≤ M.card)
    (f : Finset α → ℝ) :
    (∑ i ∈ M, bitDifference M k f i ^ 2) / M.card ≤
      4 * smean M k (fun X => (f X - smean M k f) ^ 2) / k := by
  have hkM : k < M.card := by omega
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hM : (2 : ℝ) ≤ M.card := by exact_mod_cast (by omega : 2 ≤ M.card)
  have hM0 : (0 : ℝ) < M.card := by linarith
  have hM1 : (M.card : ℝ) - 1 ≠ 0 := by linarith
  let p : ℝ := (k : ℝ) / M.card
  let θ : ℝ := 1 - 1 / (M.card : ℝ)
  have hhalf' : p ≤ 1 / 2 := by
    unfold p
    rw [div_le_iff₀ hM0]
    have h : (k : ℝ) + k ≤ M.card := by exact_mod_cast hhalf
    linarith
  have hθ : (1 / 2 : ℝ) ≤ θ := by
    unfold θ
    have h : 1 / (M.card : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hM0 (by norm_num)).mpr (by linarith)
    linarith
  have hs : (1 / 4 : ℝ) ≤ (1 - p) * θ := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hθ (by norm_num) (by linarith)
  let S : ℝ := ∑ i ∈ M, bitDifference M k f i ^ 2
  have hS : 0 ≤ S := by unfold S; positivity
  have hm := bit_projection_variance hk hkM f
  change p * (1 - p) * ((M.card : ℝ) / (M.card - 1)) *
      ∑ i ∈ M, bitCoeff M k f i ^ 2 ≤ _ at hm
  have hcoef : p * (1 - p) * ((M.card : ℝ) / (M.card - 1)) *
      ∑ i ∈ M, bitCoeff M k f i ^ 2 = p * (1 - p) * θ * S := by
    simp only [bitCoeff, mul_pow, ← mul_sum, S, θ]
    field_simp
  rw [hcoef] at hm
  have hlow : p / 4 * S ≤ p * (1 - p) * θ * S := by
    have hp : 0 ≤ p := by unfold p; positivity
    nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hp hS)]
  change S / M.card ≤ _
  apply (le_div_iff₀ hK).2
  calc
    _ = 4 * (p / 4 * S) := by unfold p; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans hm) (by norm_num)

end WindowSlices
