module

public import Joined.First45.Bad

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The bad-label estimate used at the start of §8. Here `f` is the missing
indicator and `Z` consists of labels with passing link density below ε. -/
theorem star_bad_labels (V Z : Finset ℕ) (a : ℕ) (hZ : Z ⊆ V)
    (ha : a + 1 ≤ V.card) (f : Finset ℕ → ℝ)
    (h0 : ∀ A, 0 ≤ f A) (h1 : ∀ A, f A ≤ 1)
    (δ ε : ℝ) (hsmall : ε + δ ≤ 1 / 4)
    (hmean : avg V (a + 1) f ≤ δ)
    (hbad : ∀ y ∈ Z, 1 - ε ≤ avg (V.erase y) a (fun A => f (insert y A))) :
    (((a : ℝ) + 1) * Z.card / V.card) ≤ 2 * δ := by
  let μ : ℝ := ((a : ℝ) + 1) * Z.card / V.card
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have he :
      μ * (1 - ε - δ - 1 / (2 * (1 : ℝ))) ≤ 1 * δ / 2 :=
    First45.bad_labels (f := f) hZ ha h0 h1 (by norm_num) hmean hbad
  have hcoef : (1 : ℝ) / 4 ≤ 1 - ε - δ - 1 / (2 * (1 : ℝ)) := by linarith
  have h := (mul_le_mul_of_nonneg_left hcoef hμ).trans he
  change μ ≤ 2 * δ
  linarith

/-- Bound the expected number of marked labels in the sparse link,
using `First45.bad_labels` with the passing indicator. -/
theorem star_marked_labels (V H : Finset ℕ) (a : ℕ) (hH : H ⊆ V)
    (ha : a + 1 ≤ V.card) (f : Finset ℕ → ℝ)
    (h0 : ∀ A, 0 ≤ f A) (h1 : ∀ A, f A ≤ 1)
    (γ κ : ℝ) (hγ : γ < κ)
    (hmean : avg V (a + 1) f ≤ γ)
    (hmark : ∀ y ∈ H, κ ≤ avg (V.erase y) a (fun A => f (insert y A))) :
    (((a : ℝ) + 1) * H.card / V.card) ≤ γ / (κ - γ)^2 := by
  let μ : ℝ := ((a : ℝ) + 1) * H.card / V.card
  have hc : 0 < κ - γ := sub_pos.mpr hγ
  have he :
      μ * (1 - (1 - κ) - γ - 1 / (2 * (1 / (κ - γ)))) ≤ (1 / (κ - γ)) * γ / 2 :=
    First45.bad_labels (f := f) hH ha h0 h1 (one_div_pos.mpr hc) hmean
      (fun y hy => by simpa using hmark y hy)
  have hcoef : (1 - (1 - κ) - γ - 1 / (2 * (1 / (κ - γ)))) = (κ - γ) / 2 := by
    field_simp
    ring
  rw [hcoef] at he
  change μ ≤ γ / (κ - γ)^2
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 * (κ - γ) by positivity)
  rw [show 1 / (κ - γ) * γ / 2 * (2 * (κ - γ)) = γ by field_simp] at hh
  exact (le_div_iff₀ (sq_pos_of_pos hc)).2 (by nlinarith)

end Window.Recover
