module

public import CancellativeFive.Charge16
public import CancellativeFive.Residual
public import CancellativeFive.Foundation

@[expose] public section

/-! The weighted theorem `3125 λ ≤ 1` for cancellative 5-graphs and its
integer corollaries `3125 ex₅(n) ≤ n⁵` and `ex₅(n) = P(n)` for `5 ∣ n`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With `∑ x² = 1/5` a maximiser is uniform on one edge, so `λ ≤ 1/3125`. -/
theorem uniform_case {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsMax H x)
    (hpos : 0 < poly H x) (hs : ∑ i, x i ^ 2 = 1 / 5) : poly H x ≤ 1 / 3125 := by
  have x0 := hx.1.1
  have c := cap hc.1 hx hpos
  have t0 : ∀ i ∈ (univ : Finset V), 0 ≤ x i * (1 / 5 - x i) :=
    fun i _ => mul_nonneg (x0 i) (by linarith [c i])
  have tz : ∑ i, x i * (1 / 5 - x i) = 0 := by
    have : ∑ i, x i * (1 / 5 - x i) = 1 / 5 * ∑ i, x i - ∑ i, x i ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, hx.1.2, hs]; ring
  have each := (sum_eq_zero_iff_of_nonneg t0).mp tz
  have val : ∀ i ∈ supp x, x i = 1 / 5 := by
    intro i hi
    have h0 : x i ≠ 0 := (mem_filter.mp hi).2
    have := each i (mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h0
    · linarith
  have card5 : (supp x).card = 5 := by
    have := sum_supp x id rfl
    simp only [id] at this
    rw [hx.1.2, sum_congr rfl val, sum_const, nsmul_eq_mul] at this
    have : ((supp x).card : ℝ) = 5 := by linarith
    exact_mod_cast this
  have one : (inSupp H x).card ≤ 1 := by
    apply card_le_one.mpr
    intro E hE F hF
    have hE' := mem_filter.mp hE
    have hF' := mem_filter.mp hF
    have e1 : E = supp x := eq_of_subset_of_card_le hE'.2 (by rw [card5, hc.1 E hE'.1])
    have e2 : F = supp x := eq_of_subset_of_card_le hF'.2 (by rw [card5, hc.1 F hF'.1])
    rw [e1, e2]
  rw [← poly_inSupp_eq H x]
  unfold poly
  have pe : ∀ E ∈ inSupp H x, ∏ i ∈ E, x i = (1 / 5) ^ 5 := by
    intro E hE
    have hE' := mem_filter.mp hE
    rw [prod_congr rfl fun i hi => val i (hE'.2 hi), prod_const, hc.1 E hE'.1]
  rw [sum_congr rfl pe, sum_const, nsmul_eq_mul]
  have : ((inSupp H x).card : ℝ) ≤ 1 := by exact_mod_cast one
  nlinarith

/-- **Weighted theorem.** For a cancellative 5-graph, `3125 · poly ≤ 1` on the simplex. -/
theorem weighted {H : Finset (Finset V)} (hc : Canc H) {y : V → ℝ} (hy : y ∈ Simplex V) :
    3125 * poly H y ≤ 1 := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hy.2
    simp at this
  obtain ⟨x, hx0⟩ := exists_minMax H
  have hx := hx0.toCov
  have hyx := hx.1.2 y hy
  suffices 3125 * poly H x ≤ 1 by linarith
  by_contra hl
  push Not at hl
  have hl' : 1 ≤ 3125 * poly H x := hl.le
  rcases supp_cases hc hx hl' with h | h | h
  · exact Bounds.not15 hc hx hl' h
  · exact Bounds.not16 hc hx hl' h
  · have := uniform_case hc hx.1 (by linarith) h
    linarith

end CancellativeFive.Weighted

namespace CancellativeFive

open Finset Weighted

/-- **Sharp density bound.** `3125 ex₅(n) ≤ n⁵`. -/
theorem sharp_proof (n : ℕ) : 3125 * ex₅ n ≤ n ^ 5 := by
  obtain ⟨H, hv, he⟩ := attained n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(belowFive (by norm_num)).1]; simp
  have hc : Canc H := hv
  set x : Fin n → ℝ := fun _ => 1 / n
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : x ∈ Simplex (Fin n) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have w := weighted hc hx
  have pe : poly H x = H.card * (1 / (n : ℝ)) ^ 5 := by
    unfold poly
    rw [sum_congr rfl fun E hE => by rw [prod_const, hc.1 E hE], sum_const, nsmul_eq_mul]
  rw [pe] at w
  have : (3125 * H.card : ℝ) ≤ (n : ℝ) ^ 5 := by
    have h5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    rw [div_pow, one_pow] at w
    rw [← mul_assoc, mul_one_div, div_le_iff₀ h5, one_mul] at w
    exact w
  rw [he]
  exact_mod_cast this

theorem P_mul (k : ℕ) : P (5 * k) = k ^ 5 := by
  unfold P
  rw [prod_congr rfl fun j hj => (show (5 * k + j) / 5 = k by
    have := mem_range.mp hj; omega), prod_const, card_range]

/-- **Multiples of five.** -/
theorem multiples_proof (n : ℕ) (h : 5 ∣ n) : ex₅ n = P n := by
  obtain ⟨k, rfl⟩ := h
  apply le_antisymm _ (balanced _)
  have s := sharp_proof (5 * k)
  rw [P_mul, mul_pow] at *
  norm_num at s
  nlinarith

end CancellativeFive
