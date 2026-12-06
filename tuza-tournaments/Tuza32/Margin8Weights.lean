module

public import Tuza32.Margin8States
public import Tuza32.MarginCert8

@[expose] public section

/-!
# Tuza 32, `n ≡ 8 (mod 12)`: the design's weights are the certified weights

`tabW t κ uO i` sums, over lean11's type table for `n ≡ 8 (mod 12)` (`Spec.table 8`, counts at
`t = tOf n`), the count of each type times its state weight `uw` (Margin8States.lean, `d = 3t + 3`).
`tabW_eq`: it equals `Wn · R8.WW t κ uO i`, with `Wn = 3 + q₁₁₁ = (9t + 14 - κ)/(3t + 6 - κ)` the total
state weight and `R8.WW` the closed-form weights of MarginCert8.lean (w11 symb.weights, residue 8).
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin8

open Tuza32 Tuza32.Margin

/-- The table's weighted type sum. -/
def tabW (t κ : ℚ) (uO : Bool) (i : ℕ) : ℚ :=
  ((Tuza32.Spec.table 8).map fun e =>
    ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) * uw e.1 uO (3 * t + 3) κ i).sum

lemma pd_nil (d κ : ℚ) (c : ℕ) : pdKey (([] : List ℕ) : Multiset ℕ) d κ c = if c = 0 then 1 else 0 := by
  simp [pdKey]
lemma pd_1 (d κ : ℚ) (c : ℕ) : pdKey (([1] : List ℕ) : Multiset ℕ) d κ c = w1 d κ c := by
  simp [pdKey]
lemma pd_2 (d κ : ℚ) (c : ℕ) : pdKey (([2] : List ℕ) : Multiset ℕ) d κ c = w2 d κ c := by
  simp [pdKey]
lemma pd_11 (d κ : ℚ) (c : ℕ) : pdKey (([1, 1] : List ℕ) : Multiset ℕ) d κ c = wU d κ false c := by
  simp [pdKey]
lemma pd_21 (d κ : ℚ) (c : ℕ) : pdKey (([2, 1] : List ℕ) : Multiset ℕ) d κ c = wD d κ c := by
  simp [pdKey]
lemma pd_111 (d κ : ℚ) (c : ℕ) : pdKey (([1, 1, 1] : List ℕ) : Multiset ℕ) d κ c = wG d κ c := by
  simp [pdKey]

/-- `uw` over the single denominator `d - κ + 3`. -/
lemma uw_J (k : Tuza32.Spec.Key) (uO : Bool) (d κ : ℚ) (i : ℕ) (h : d - κ + 3 ≠ 0) :
    uw k uO d κ i = (2 * (κ - 2) * wB k uO s111 d (κ - 3) i +
      (d - κ + 3) * ∑ p : Fin 3, wB k uO (sI p) d (κ - 2) i) * (d - κ + 3)⁻¹ := by
  have e : (d - κ + 3) * (∑ p : Fin 3, wB k uO (sI p) d (κ - 2) i) * (d - κ + 3)⁻¹ =
      ∑ p : Fin 3, wB k uO (sI p) d (κ - 2) i := by
    rw [mul_comm (d - κ + 3), mul_inv_cancel_right₀ h]
  unfold uw q111
  rw [add_mul, e, div_eq_mul_inv]
  ring

set_option maxHeartbeats 20000000 in
/-- **The design weights are the certified weights.** -/
theorem tabW_eq (t κ : ℚ) (uO : Bool) (i : ℕ) (hi : i < 4) (ht : 0 ≤ t) (hκ : κ < 3 * t + 6) :
    tabW t κ uO i = (9 * t + 14 - κ) / (3 * t + 6 - κ) * R8.WW t κ uO i := by
  have h1 : (3 * t + 3 : ℚ) - κ + 3 ≠ 0 := by intro h; linarith
  have h1' : (3 * t + 6 - κ : ℚ) ≠ 0 := by intro h; linarith
  have d0 : (3 * t + 3 : ℚ) ≠ 0 := by intro h; linarith
  have d1 : (3 * t + 3 : ℚ) - 1 ≠ 0 := by intro h; linarith
  have d2 : (3 * t + 3 : ℚ) - 2 ≠ 0 := by intro h; linarith
  have e1 : (3 * t + 1 : ℚ) ≠ 0 := by intro h; linarith
  have e2 : (3 * t + 2 : ℚ) ≠ 0 := by intro h; linarith
  have e4 : (9 * t + 14 - κ : ℚ) ≠ 0 := by intro h; linarith
  have hK' : (D2 (3 * t + 3))⁻¹ = (3 * t + 3 - 2) * (D3 (3 * t + 3))⁻¹ := by
    rw [show D3 (3 * t + 3) = D2 (3 * t + 3) * (3 * t + 3 - 2) from rfl, mul_inv, mul_left_comm,
      mul_inv_cancel₀ d2, mul_one]
  have hR : ∀ W : ℚ, (9 * t + 14 - κ) / (3 * t + 6 - κ) * (W / R8.WDen t κ) =
      W * ((3 * t + 3 - κ + 3)⁻¹ * (D3 (3 * t + 3))⁻¹) / 8 := by
    intro W
    have hP : (3 * t + 3) * (3 * t + 2) * (3 * t + 1) ≠ (0 : ℚ) := mul_ne_zero (mul_ne_zero d0 e2) e1
    rw [show (3 * t + 3 - κ + 3 : ℚ) = 3 * t + 6 - κ by ring,
      show D3 (3 * t + 3) = (3 * t + 3) * (3 * t + 2) * (3 * t + 1) by unfold D3; ring]
    unfold R8.WDen
    generalize (3 * t + 3) * (3 * t + 2) * (3 * t + 1) = P at hP ⊢
    generalize (9 * t + 14 - κ : ℚ) = Q at e4 ⊢
    generalize (3 * t + 6 - κ : ℚ) = A at h1' ⊢
    field_simp
  rw [R8.WW, hR]
  interval_cases i <;> cases uO <;>
  · simp only [tabW, Tuza32.Spec.table, Tuza32.Spec.K, List.map, List.sum_cons, List.sum_nil,
      uw_J (d := 3 * t + 3) (κ := κ) (h := h1), wB,
      pd_nil, pd_1, pd_2, pd_11, pd_21, pd_111, Aof, Fin.sum_univ_three, sum_range_succ,
      sum_range_zero, Multiset.map_coe, Multiset.sum_coe, stN, s111, sI]
    generalize (3 * t + 3 - κ + 3)⁻¹ = J
    norm_num [Fin.ext_iff, w1, w2, wU, wD, wG]
    simp only [div_eq_mul_inv, mul_inv, hK']
    generalize (D3 (3 * t + 3))⁻¹ = K
    simp only [R8.WP, F2, F3, R8.WP_e0_0, R8.WP_e0_1, R8.WP_e0_2, R8.WP_e0_3, R8.WP_e1_0,
      R8.WP_e1_1, R8.WP_e1_2, R8.WP_e1_3]
    ring

end Tuza32.Margin8

end
