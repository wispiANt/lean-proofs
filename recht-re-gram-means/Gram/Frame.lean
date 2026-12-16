module

public import Gram.Construction

@[expose] public section

open Finset Real
noncomputable section
namespace Gram.Strings.Unsigned
variable {n r : ℕ} {s : Finset (Fin n)}

def charge (i j : Fin n) : ℝ := if i = j then 1 else 2

lemma frame_charge (hc : s.card = r) {i : Fin n} (hi : i ∈ s) :
    ∑ j ∈ s, charge i j * (frame r i j)^2 ≤ 1 + (r : ℝ)⁻¹ := by
  have hr : 0 < r := hc ▸ card_pos.mpr ⟨i,hi⟩
  by_cases he : r = 1
  · rw [he]
    rw [sum_eq_single_of_mem i hi]
    · norm_num [charge, frame]
    · intro j _ hj; simp [frame, Ne.symm hj]
  have h2 := off (show 1 < r by omega)
  rw [← add_sum_erase _ _ hi, frame_self hr]
  have hs : ∀ j ∈ s.erase i, charge i j * (frame r i j)^2 =
      2 * ((r:ℝ)⁻¹)^2 / (1-(r:ℝ)⁻¹) := by
    intro j hj
    have e := (mem_erase.mp hj).1.symm
    simp [charge, frame, he, e, div_pow, Real.sq_sqrt h2.le, mul_div_assoc]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, card_erase_of_mem hi, hc,
    Nat.cast_sub hr, Nat.cast_one]
  simp only [diagFrame, he, ite_false, charge, ite_true, sq_sqrt h2.le]
  apply le_of_eq
  have hp : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hu : (r:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

lemma frame_apply (_hc : s.card = r) {i : Fin n} (hi : i ∈ s) (he : 1 < r)
    (x : Fin n → ℝ) :
    ∑ j ∈ s, frame r i j * x j =
      (x i - (r:ℝ)⁻¹ * ∑ j ∈ s, x j) / √(1 - (r:ℝ)⁻¹) := by
  simp only [frame, he.ne', ite_false, div_mul_eq_mul_div, sub_mul, ite_mul,
    one_mul, zero_mul, ← sum_div, sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_eq_of_mem _ _ _ hi]

lemma variance (hc : s.card = r) (hr : 1 < r) (x : Fin n → ℝ) (a b : ℝ) :
    (∑ i ∈ s, (a + b * ∑ j ∈ s, frame r i j * x j)^2) ≤
      r * a^2 + (b^2 / (1 - (r:ℝ)⁻¹)) * ∑ j ∈ s, (x j)^2 := by
  let u := (r : ℝ)⁻¹ * ∑ j ∈ s, x j
  let c := b / √(1 - (r : ℝ)⁻¹)
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have e : (∑ i ∈ s, x i) = r*u := by unfold u; field_simp
  have h (i : Fin n) (hi : i ∈ s) :
      (a + b * ∑ j ∈ s, frame r i j * x j)^2 =
      (a-c*u)^2 + (2*c*(a-c*u))*x i + c^2*(x i)^2 := by
    rw [frame_apply hc hi hr]
    unfold c u
    ring
  have ec : b^2 / (1 - (r:ℝ)⁻¹) = c^2 := by
    unfold c
    rw [div_pow, sq_sqrt (off hr).le]
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    hc, ← Finset.mul_sum, ← Finset.mul_sum, e, ec]
  nlinarith [mul_nonneg hp.le (sq_nonneg (c*u))]

lemma frame_bound (hc : s.card = r) (x : Fin n → ℝ) (a b : ℝ) :
    (∑ i ∈ s, (a + b * ∑ j ∈ s, frame r i j * x j)^2) ≤
      (if r = 1 then 2 else 1 : ℝ) * r * a^2 + 2*b^2 * ∑ j ∈ s, (x j)^2 := by
  by_cases he : r = 1
  · rw [he] at hc ⊢
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    simp [frame]
    nlinarith [sq_nonneg (a - b*x i)]
  by_cases hz : r = 0
  · rw [hz] at hc ⊢; simp [card_eq_zero.mp hc]
  have hr : 1 < r := by omega
  refine (variance hc hr x a b).trans ?_
  rw [ite_eq_right he, one_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (off hr)]
  have e : (r : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ r by omega))
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg b)]
end Gram.Strings.Unsigned
