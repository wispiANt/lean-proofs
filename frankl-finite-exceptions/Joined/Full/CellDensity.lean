module

public import Joined.Tree.ActualMarkedNodeLikelihood

@[expose] public section

/-! One second moment bound for the likelihood of a pool, for marked and for full tilts:
only the slot density `ρ`, a lower bound of the weights and their oscillation at `ρ` enter. -/

open Finset Window LastTools WindowTree
open scoped BigOperators

namespace WindowFull

/-- The constant of the exponent, for weights `≥ 1/D` with oscillation `D` at the slot density. -/
noncomputable def tiltConstant (D : ℝ) : ℝ :=
  12 * (1 + Real.exp (64 * D^2) + 64 * D^2) * (64 * D)^2

theorem tiltConstant_pos {D : ℝ} (hD : 0 < D) : 0 < tiltConstant D := by
  unfold tiltConstant; positivity

variable {α : Type*} [DecidableEq α]

theorem cell_density {A : Finset α} {w : α → ℝ} {k j i r b : ℕ} {D ρ τ : ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hρ' : 24 * ρ ≤ 1) (hr : 0 < r) (hlow : ∀ x ∈ A, 1 / D ≤ w x)
    (hosc : ∀ x ∈ A, ∀ y ∈ A, ρ * |w x - w y| ≤ D)
    (hsq : ρ^2 * ∑ x ∈ A, (w x - 1)^2 ≤ r * τ^2)
    (hi : (i : ℝ) ≤ 4 * ρ * k) (hj : (j : ℝ) ≤ 4 * ρ * A.card) (hk : 1 ≤ k)
    (hkA : k ≤ A.card) (hsize : A.card ≤ 3 * (A.card - k))
    (hscale : (k : ℝ) / (A.card + 1 - k : ℕ) ≤ 12 * b / r) :
    let Q (T : Finset α) := Real.exp (logCellLikelihood A w j i T)
    smean A k (fun T => (Q T / smean A k Q - 1)^2) ≤
      Real.exp (b * (tiltConstant D * τ^2)) - 1 := by
  intro Q
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hi₁ : 6 * i ≤ k := by
    have : 6 * (i : ℝ) ≤ k := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hj₁ : 6 * j ≤ A.card := by
    have : 6 * (j : ℝ) ≤ A.card := by nlinarith [(Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)]
    exact_mod_cast this
  have h := pool_likelihood_second_moment A w k j i (1 / D) (4 * ρ) (D / ρ) (64 * D^2)
    (by positivity) (by positivity) (by positivity) hlow
    (fun x hx y hy => by rw [le_div_iff₀ hρ, mul_comm]; exact hosc x hx y hy)
    (by omega) (by omega) hsize (by omega) (by omega) hi hj
    (le_of_eq (by field_simp; norm_num))
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  have hs₀ : 0 ≤ ∑ x ∈ A, (w x - 1)^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (1 + Real.exp (64 * D^2) + 64 * D^2) * (2 * (8 * (4 * ρ) / (1 / D)))^2 * (12 * b / r) *
        ∑ x ∈ A, (w x - 1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hs₀
    _ = (12 * (1 + Real.exp (64 * D^2) + 64 * D^2) * (64 * D)^2 * b / r) *
        (ρ^2 * ∑ x ∈ A, (w x - 1)^2) := by field_simp; ring
    _ ≤ (12 * (1 + Real.exp (64 * D^2) + 64 * D^2) * (64 * D)^2 * b / r) * (r * τ^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by unfold tiltConstant; field_simp

end WindowFull
