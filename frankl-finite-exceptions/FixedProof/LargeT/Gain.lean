module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ}

theorem one_sub_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have h2 := Real.add_one_le_exp (x / (1 - x))
  have h3 : x / (1 - x) + 1 = (1 - x)⁻¹ := by
    have : 1 - x ≠ 0 := by linarith
    exact eq_inv_of_mul_eq_one_left (by rw [add_mul, div_mul_cancel₀ _ this]; ring)
  rw [h3] at h2
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (by linarith : (0:ℝ) ≤ 1 - 2 * x)]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by linarith) (h2.trans (Real.exp_le_exp.mpr h4))

/-- one removal multiplies the product at least by `e^(cX/4 - rτ)` -/
theorem gain {b c s τ X : ℝ} (hc : 0 < c) (hc1 : c < 1) (hb : c ≤ b) (hrb : 1 + c ≤ r * b) (hs : 0 ≤ s) (hsr : s * r ≤ c / 4)
    {x : Fin r → ℝ} (l k : Fin r) (hl : ∀ i, x l ≤ x i) (hk : x k = X) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ X)
    (hX : X ≤ c / 4) (hb1 : ∀ i, 0 ≤ 1 - b * x i + s * x i + τ) :
    Real.exp (c / 4 * X - r * τ) * ∏ i, (1 - b * x i + s * x i + τ) ≤ 1 - x l := by
  have h1 : ∏ i, (1 - b * x i + s * x i + τ) ≤ Real.exp (∑ i, (-(b * x i) + s * x i + τ)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => hb1 i) fun i _ => ?_
    have := Real.add_one_le_exp (-(b * x i) + s * x i + τ); linarith
  have hl0 := hx l
  have h2 : (r - 1) * x l + X ≤ ∑ i, x i := by
    rw [← add_sum_erase univ x (mem_univ k), hk]
    have h3 : ∑ _i ∈ univ.erase k, x l ≤ ∑ i ∈ univ.erase k, x i := sum_le_sum fun i _ => hl i
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by have := k.isLt; omega)] at h3
    push_cast at h3; linarith
  have h3 : ∑ i, x i ≤ r * X := by
    have h4 : ∑ i, x i ≤ ∑ _i : Fin r, X := sum_le_sum fun i _ => (hx i).2
    simpa using h4
  refine le_trans ?_ (one_sub_ge hl0.1 (by linarith [hl0.2]))
  calc _ ≤ Real.exp (c / 4 * X - r * τ) * Real.exp (∑ i, (-(b * x i) + s * x i + τ)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h5 : b * ((r - 1) * x l + X) ≤ b * ∑ i, x i := by gcongr; linarith
      have h6 : s * ∑ i, x i ≤ c / 4 * X := by
        calc _ ≤ s * (r * X) := by gcongr
          _ = s * r * X := by ring
          _ ≤ _ := by gcongr; linarith [hl0.1, hl0.2]
      have h7 : c * (X - x l) ≤ b * (X - x l) := mul_le_mul_of_nonneg_right hb (by linarith [hl0.2])
      have h8 : (1 + c) * x l ≤ r * b * x l := mul_le_mul_of_nonneg_right hrb hl0.1
      have h9 : 2 * x l ^ 2 ≤ c / 2 * x l := by nlinarith [hl0.1, hl0.2]
      have h10 : c * x l ≤ c * X := by gcongr; exact hl0.2
      nlinarith

/-- a power stays below its chord with a quadratic gap -/
theorem chord {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 1) (m : ℕ) :
    (1 - x) * u ^ (m + 2) ≤ (1 - u) * x ^ (m + 2) + (u - x) - (1 - x) * ((u - x) * (1 - u)) := by
  induction m with
  | zero => exact le_of_eq (by ring)
  | succ m ih =>
    have h1 : x ^ (m+2) ≤ u ^ (m+2) := pow_le_pow_left₀ hx hxu _
    have h2 : 0 ≤ (1 - x) * (1 - u) * (u ^ (m+2) - x ^ (m+2)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    rw [pow_succ u, pow_succ x]; nlinarith

/-- `h ≤ (1 - b + b h)^r + κ` and `h` away from `1` give `h ≤ 1/Z + κ'` -/
theorem root_bound (hr : 3 ≤ r) {b ρ x κ g : ℝ} (hρ : 1 < ρ) (hb0 : 0 < b) (hb1 : b < 1)
    (hid : (1 - b + b / ρ ^ r) * ρ = 1) (hx0 : 0 ≤ x) (hg : 0 < g) (hxg : g ≤ b * x) (hκ : 0 ≤ κ)
    (h : 1 - x ≤ (1 - b * x) ^ r + κ) : b * (1 - x) ≤ b / ρ ^ r + κ / g := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hρ0 : 0 < ρ := by linarith
  set x0 := 1 / ρ with hx0d
  have e0 : 1 - b + b / ρ ^ (m+2) = x0 := by rw [hx0d, eq_div_iff hρ0.ne']; exact hid
  have ez : x0 ^ (m+2) = 1 / ρ ^ (m+2) := by rw [hx0d, div_pow, one_pow]
  have x01 : x0 < 1 := by rw [hx0d, div_lt_one hρ0]; exact hρ
  have x00 : 0 < x0 := by positivity
  by_cases hu : x0 ≤ 1 - b * x
  · have hbx : 0 ≤ b * x := by positivity
    have h1 := chord x00.le hu (by linarith) m
    -- the chord is the line `1 - x`
    have h2 : (1 - (1 - b * x)) * x0 ^ (m+2) + ((1 - b * x) - x0) = (1 - x0) * (1 - x) := by
      have e1 : 1 - x0 = b * (1 - x0 ^ (m+2)) := by rw [ez, ← e0]; ring
      rw [show (1 - b * x) - x0 = (1 - x0) - b * x by ring, e1]; ring
    rw [h2] at h1
    have h3 : (1 - b * x) ^ (m+2) ≤ (1 - x) - ((1 - b * x) - x0) * (b * x) := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 - x0)
      linarith
    have h4 : ((1 - b * x) - x0) * (b * x) ≤ κ := by linarith
    have h5 : ((1 - b * x) - x0) * g ≤ κ := le_trans (mul_le_mul_of_nonneg_left hxg (by linarith)) h4
    have h6 : (1 - b * x) - x0 ≤ κ / g := by rwa [le_div_iff₀ hg]
    linarith
  · push Not at hu
    have : 0 ≤ κ / g := by positivity
    linarith

theorem prod_perturb {c σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (hσr : r * σ ≤ c) {u : Fin r → ℝ}
    (hu : ∀ i, c ≤ u i) (hu1 : ∀ i, u i ≤ 1) : ∏ i, (u i + σ) ≤ ∏ i, u i + 2 * (r * σ / c) := by
  have h0 : 0 ≤ ∏ i, u i := prod_nonneg fun i _ => hc.le.trans (hu i)
  have h1 : ∏ i, u i ≤ 1 := prod_le_one₀ (fun i _ => hc.le.trans (hu i)) fun i _ => hu1 i
  have h2 : ∏ i, (u i + σ) ≤ ∏ i, (u i * (1 + σ / c)) := by
    refine prod_le_prod₀ (fun i _ => by linarith [hu i]) fun i _ => ?_
    have : σ ≤ u i * (σ / c) := by
      rw [mul_div_assoc', le_div_iff₀ hc, mul_comm]; exact mul_le_mul_of_nonneg_right (hu i) hσ
    linarith
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h2
  have h3 : (1 + σ / c) ^ r ≤ 1 + 2 * (r * σ / c) := by
    have h4 : (1 + σ / c) ^ r ≤ Real.exp (r * σ / c) := by
      have := Real.add_one_le_exp (σ / c)
      calc _ ≤ Real.exp (σ / c) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h5 : r * σ / c ≤ 1 := by rw [div_le_one hc]; exact hσr
    have h6 : 0 ≤ r * σ / c := by positivity
    have h7 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := r * σ / c) (by rw [abs_of_nonneg h6]; exact h5))).2
    nlinarith
  have h8 : 0 ≤ r * σ / c := by positivity
  calc _ ≤ _ := h2
    _ ≤ (∏ i, u i) * (1 + 2 * (r * σ / c)) := by gcongr
    _ ≤ _ := by nlinarith

end LargeT
