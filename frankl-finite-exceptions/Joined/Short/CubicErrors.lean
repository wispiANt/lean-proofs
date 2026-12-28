module

public import Joined.Full.Errors
public import Joined.Short.CoreIndexJ

@[expose] public section

/-! §27.1(a): the error terms of `core_index_J` for the tilt of `cubic_tilt`. They are at most
`161 q^(1-J) M d_L` plus `W (M/√κ) (𝖰 + 𝖣₁)`. -/

open Finset Window WindowFull
open scoped BigOperators

namespace WindowShort

theorem root_le {x a b W : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) :
    Real.sqrt (W * (x^2 * (a * b))) ≤ Real.sqrt W * x * (a + b) := by
  rw [Real.sqrt_mul hW, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha hb, sq_nonneg (a - b)]) (sq_nonneg _)

/-- The failures of the tilted tree. -/
theorem failure_cubic (C c T A : ℝ) (B₀ J q : ℕ) (hC : 0 < C) (hT : 0 < T)
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (L : ℕ) (δ κ Qh D x G : ℝ), 0 ≤ δ → 1 ≤ ((4 * q * L : ℕ) : ℝ) → 0 < κ →
      0 ≤ Qh → 0 ≤ D → 0 ≤ x → x^2 = ((4 * q * L : ℕ) : ℝ)^2 / κ →
      G ≤ T * (36 * A^2 * (3 * ((4 * q * L : ℕ) : ℝ)) * Qh / κ) →
      ((4 * q * L : ℕ) : ℝ) * δ / (q : ℝ)^(J - 1) ≤ D →
      2 * ((C*B₀+18*(B₀ : ℝ)^2)*B₀+2) * (q : ℝ)^(J - 1) * δ^(min c 1) ≤ 1 → 0 < min c 1 →
      2 * ((4 * q * L : ℕ) : ℝ) * failureJ C c 1 B₀ J q (Real.sqrt (G + G)) δ ≤
        161 * (((4 * q * L : ℕ) : ℝ) * δ / (q : ℝ)^(J - 1)) + W * x * (Qh + D) := by
  let X := (C*B₀+18*(B₀ : ℝ)^2)*B₀+2
  let Y := B₀ * (Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2)) * Real.exp (B₀*1^2/2)) + 2
  let Q : ℝ := (q : ℝ)^(J - 1)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ : 0 < Q := by positivity
  let V := 216 * T * A^2 * Q
  have hV : 0 ≤ V := by positivity
  refine ⟨2 * Y * Real.sqrt V, by positivity, ?_⟩
  intro L δ κ Qh D x G hδ hM hκ hQh hD hx hx₂ hG htd hsmall hc'
  set M : ℝ := ((4 * q * L : ℕ) : ℝ)
  have hM₀ : 0 < M := by linarith
  set c' := min c 1
  have hpow : δ^(1 + c') = δ * δ^c' := by
    rw [Real.rpow_add' hδ (by positivity), Real.rpow_one]
  have hroot : M * (Real.sqrt (G + G) * Real.sqrt δ) ≤ Real.sqrt V * x * (Qh + D) := by
    refine le_trans ?_ (root_le hx hQh hD hV)
    rcases le_total (G + G) 0 with h | h
    · rw [Real.sqrt_eq_zero'.mpr h]; simp
    rw [← Real.sqrt_mul h, ← Real.sqrt_sq hM₀.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h₁ : M * δ ≤ Q * D := by
      rw [div_le_iff₀ hQ] at htd; linarith
    calc M^2 * ((G + G) * δ) = M * (2 * G) * (M * δ) := by ring
      _ ≤ M * (2 * (T * (36 * A^2 * (3 * M) * Qh / κ))) * (Q * D) := by gcongr
      _ = V * (M^2 / κ * (Qh * D)) := by dsimp only [V]; ring
      _ = _ := by rw [hx₂]
  have hlast := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * Y by positivity)
  unfold failureJ
  change 2 * M * (80 * (δ / Q) + X * δ^(1 + c') + (Real.sqrt (G + G) * Real.sqrt δ) * Y) ≤ _
  rw [hpow]
  have t₂ : 2 * M * (X * (δ * δ^c')) ≤ M * δ / Q := by
    have : 0 ≤ M * δ / Q := by positivity
    calc _ = (2 * X * Q * δ^c') * (M * δ / Q) := by field_simp
      _ ≤ 1 * (M * δ / Q) := mul_le_mul_of_nonneg_right hsmall this
      _ = _ := one_mul _
  have e : 2 * M * (80 * (δ / Q) + X * (δ * δ^c') + (Real.sqrt (G + G) * Real.sqrt δ) * Y) =
      160 * (M * δ / Q) + 2 * M * (X * (δ * δ^c')) +
        2 * Y * (M * (Real.sqrt (G + G) * Real.sqrt δ)) := by ring
  rw [e]
  have e₂ : 2 * Y * (Real.sqrt V * x * (Qh + D)) = 2 * Y * Real.sqrt V * x * (Qh + D) := by ring
  rw [e₂] at hlast
  change _ ≤ 161 * (M * δ / Q) + _
  linarith

/-- The residual and the sampling fractions. -/
theorem rows_cubic (T A C₃ V₀ : ℝ) (hT : 0 < T) (hA : 0 ≤ A) (hC₃ : 0 ≤ C₃) (hV₀ : 0 ≤ V₀) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ M κ Qh D x G f : ℝ, 1 ≤ M → 0 < κ → M ≤ κ → 0 ≤ Qh → 1 ≤ D → 0 ≤ x →
      x^2 = M^2 / κ → 0 ≤ G → G ≤ 1 → G ≤ T * (36 * A^2 * (3 * M) * Qh / κ) →
      0 ≤ f → f^2 * κ ≤ 1 →
      Real.sqrt ((Real.exp (3 * G) - 1) * (C₃ * M * D)) +
        f * Real.sqrt ((Real.exp G - 1) * (V₀ * M^2)) ≤ W * x * (Qh + D) := by
  let V := 324 * Real.exp 3 * T * A^2 * C₃
  let V' := 108 * Real.exp 1 * T * A^2 * V₀
  have hV : 0 ≤ V := by positivity
  have hV' : 0 ≤ V' := by positivity
  refine ⟨Real.sqrt V + Real.sqrt V', by positivity, ?_⟩
  intro M κ Qh D x G f hM hκ hMκ hQh hD hx hx₂ hG₀ hG₁ hG hf hfκ
  have hM₀ : 0 < M := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have h₁ := exp_sub_one_le (x := 3 * G) (X := 3) (by positivity) (by linarith)
  have h₂ := exp_sub_one_le (x := G) (X := 1) hG₀ hG₁
  have a₁ : Real.sqrt ((Real.exp (3 * G) - 1) * (C₃ * M * D)) ≤ Real.sqrt V * x * (Qh + D) := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (root_le hx hQh hD₀ hV)
    calc _ ≤ 3 * (T * (36 * A^2 * (3 * M) * Qh / κ)) * Real.exp 3 * (C₃ * M * D) := by
          refine mul_le_mul_of_nonneg_right (h₁.trans ?_) (by positivity)
          gcongr
      _ = V * (M^2 / κ * (Qh * D)) := by dsimp only [V]; ring
      _ = _ := by rw [hx₂]
  have a₂ : f * Real.sqrt ((Real.exp G - 1) * (V₀ * M^2)) ≤ Real.sqrt V' * x * (Qh + D) := by
    refine le_trans ?_ (root_le hx hQh hD₀ hV')
    rw [← Real.sqrt_sq hf, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h₃ : f^2 * M ≤ 1 := (mul_le_mul_of_nonneg_left hMκ (sq_nonneg f)).trans hfκ
    calc _ ≤ f^2 * ((T * (36 * A^2 * (3 * M) * Qh / κ)) * Real.exp 1 * (V₀ * M^2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine mul_le_mul_of_nonneg_right (h₂.trans ?_) (by positivity)
          gcongr
      _ = f^2 * M * (V' * (M^2 / κ * Qh)) := by dsimp only [V']; ring
      _ ≤ 1 * (V' * (M^2 / κ * (Qh * D))) := by
          have : Qh ≤ Qh * D := le_mul_of_one_le_right hQh hD
          have h₄ : 0 ≤ V' * (M^2 / κ * Qh) := by positivity
          refine mul_le_mul h₃ ?_ h₄ zero_le_one
          gcongr
      _ = _ := by rw [hx₂, one_mul]
  calc _ ≤ _ := add_le_add a₁ a₂
    _ = _ := by ring

end WindowShort
