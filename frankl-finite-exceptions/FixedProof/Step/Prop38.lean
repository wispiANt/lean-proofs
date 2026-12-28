module

public import FixedProof.Step.Core

@[expose] public section

/-! **Proposition 38**: (Step) when `S H` and `S / t` are small powers of `1 / t`. `X = t^(1/32)`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r : ℕ}

/-- **Proposition 38.** With `X^32 = t`: if `S H ≤ X⁻²`, `S ≤ t X⁻²` and `h ≥ t⁻²`, then (Step) holds. -/
theorem step_small (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ (ε : ℝ) (D : ℕ), 0 < ε → ∃ X₀ η₀ : ℝ, 1 ≤ X₀ ∧ 0 < η₀ ∧
    ∀ {n t u d m K : ℕ} {h η X : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ → X₀ ≤ X → X ^ 32 = t →
      transition r m d K F δ₀ * HH h m * X ^ 2 ≤ 1 → transition r m d K F δ₀ * X ^ 2 ≤ t → 1 ≤ h * (t : ℝ) ^ 2 → StepAt r n m d K h F δ₀ ε D := by
  obtain ⟨δ₁, d1, P⟩ := step_core hr
  obtain ⟨δ₂, d2, M⟩ := Cut.tails_poly hr
  obtain ⟨C, C0, M⟩ := M 1 le_rfl 128
  refine ⟨min δ₁ δ₂, lt_min d1 d2, fun δ₀ δ0 hδ ε D ε0 => ?_⟩
  obtain ⟨D₀, κ, η₁, κ0, κ1, h10, P⟩ := P δ₀ δ0 (hδ.trans (min_le_left _ _)) ε ε0
  obtain ⟨η₂, h20, M⟩ := M δ₀ 1 δ0 (hδ.trans (min_le_right _ _)) one_pos le_rfl
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  refine ⟨1 + D + D₀ + 4 * r ^ 2 / κ + 3 * C / κ, min η₁ η₂, ?_, lt_min h10 h20, fun {n t u d m K h η X F} c hη hX Xt h1 h2 h3 => ?_⟩
  · have : 0 ≤ (D : ℝ) + D₀ + 4 * r ^ 2 / κ + 3 * C / κ := by positivity
    linarith
  obtain ⟨_, S1, _, _, _, M⟩ := M c (hη.trans (min_le_right _ _))
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  have PP := P c (hη.trans (min_le_left _ _))
  unfold StepAt
  rw [← hS] at S1 M h1 h2 PP ⊢
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have y1 : 0 ≤ 4 * r ^ 2 / κ := by positivity
  have y2 : 0 ≤ 3 * C / κ := by positivity
  have y3 : (0 : ℝ) ≤ D := by positivity
  have y4 : (0 : ℝ) ≤ D₀ := by positivity
  have X1 : 1 ≤ X := by linarith
  have X0 : 0 < X := by linarith
  have X4 : 4 * r ^ 2 ≤ κ * X := by
    have : 4 * r ^ 2 / κ ≤ X := by linarith
    rw [div_le_iff₀ κ0] at this; linarith
  have XC : 3 * C ≤ κ * X := by
    have : 3 * C / κ ≤ X := by linarith
    rw [div_le_iff₀ κ0] at this; linarith
  have hh := c.hh; have m0 := c.m0'; have H0 := c.HH0; have W0 := c.W0
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈(S : ℝ) * X⌉₊ := ⟨_, rfl⟩
  have L1 : (S : ℝ) * X ≤ L := hL ▸ Nat.le_ceil _
  have L2 : (L : ℝ) ≤ 2 * (S * X) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (S : ℝ) * X by positivity)
    rw [← hL] at this; nlinarith
  have bL : (((r - 1) * L : ℕ) : ℝ) ≤ 2 * r * (S * X) := by
    have : (((r - 1 : ℕ)) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
    push_cast
    calc _ ≤ (r : ℝ) * (2 * (S * X)) := by gcongr
      _ = _ := by ring
  have r1 : 2 * (r : ℝ) ≤ 4 * r ^ 2 := by nlinarith
  have bH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ κ := by
    refine le_of_mul_le_mul_right ?_ X0
    calc _ ≤ 2 * r * (S * X) * HH h m * X := by gcongr
      _ = 2 * r * (S * HH h m * X ^ 2) := by ring
      _ ≤ 2 * r * 1 := by gcongr
      _ ≤ κ * X := by linarith
  have bm : (((r - 1) * L : ℕ) : ℝ) ≤ κ * (h * m) := by
    refine le_of_mul_le_mul_right ?_ X0
    have ht : (t : ℝ) ≤ 2 * r * (h * m) := by
      calc (t : ℝ) ≤ (1 + η) * (r * h) * m := c.t_le
        _ ≤ (1 + 1) * (r * h) * m := by gcongr; linarith [c.η1]
        _ = _ := by ring
    calc _ ≤ 2 * r * (S * X) * X := by gcongr
      _ = 2 * r * (S * X ^ 2) := by ring
      _ ≤ 2 * r * (2 * r * (h * m)) := mul_le_mul_of_nonneg_left (h2.trans ht) (by positivity)
      _ = 4 * r ^ 2 * (h * m) := by ring
      _ ≤ κ * X * (h * m) := by gcongr
      _ = _ := by ring
  have LH : (L : ℝ) * HH h m ≤ 1 := by
    have : (L : ℝ) ≤ ((r - 1) * L : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by gcongr) (bH.trans κ1)
  have Dle : ∀ E : ℕ, (E : ℝ) ≤ X → E * S ≤ L := fun E hE => by
    have : (E : ℝ) * S ≤ L := le_trans (by rw [mul_comm]; gcongr) L1
    exact_mod_cast this
  have U := (M L LH).2
  have hU : upper m d K F L / weight n d m K ≤ κ * h * (S : ℝ) ^ 2 := by
    rw [div_le_iff₀ W0]
    have U0 : 0 ≤ upper m d K F L := sum_nonneg fun a _ => mul_nonneg (weight_nonneg _ _ _ _) (acc_nonneg F _)
    have a1 : X ≤ 1 + (L : ℝ) / S := by
      have : X ≤ (L : ℝ) / S := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have a2 : upper m d K F L * X ^ 128 ≤ C * (3 * (S * X)) * weight n d m K := by
      calc _ ≤ upper m d K F L * (1 + (L : ℝ) / S) ^ 128 := by gcongr
        _ ≤ _ := U
        _ ≤ _ := by gcongr; nlinarith only [L2, s1, X1]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = X ^ 31 := ⟨_, rfl⟩
    have Y1 : 1 ≤ Y := hY ▸ one_le_pow₀ X1
    have e1 : X ^ 32 = Y * X := by rw [hY, ← pow_succ]
    have e2 : X ^ 64 = Y ^ 2 * X ^ 2 := by rw [hY, ← pow_mul, ← pow_add]
    have e3 : X ^ 128 = Y ^ 4 * X ^ 4 := by rw [hY, ← pow_mul, ← pow_add]
    refine le_of_mul_le_mul_right (a2.trans ?_) (by positivity : 0 < X ^ 128)
    have a3 : 1 ≤ h * X ^ 64 := by rwa [← Xt, ← pow_mul] at h3
    have a4 : (S : ℝ) * X ≤ X ^ 32 := by
      rw [Xt]; refine le_trans ?_ h2
      gcongr; exact le_self_pow₀ X1 two_ne_zero
    calc C * (3 * (S * X)) * weight n d m K = 3 * C * (S * X) * 1 * weight n d m K := by ring
      _ ≤ κ * X * X ^ 32 * (h * X ^ 64) * weight n d m K := by gcongr
      _ = κ * h * 1 ^ 2 * (Y ^ 3 * X ^ 4 * 1) * weight n d m K := by rw [e1, e2]; ring
      _ ≤ κ * h * (S : ℝ) ^ 2 * (Y ^ 3 * X ^ 4 * Y) * weight n d m K := by gcongr
      _ = _ := by rw [e3]; ring
  obtain ⟨a, b, a1, a2, a3⟩ := PP L (Dle D₀ (by linarith)) bH bm hU
  exact ⟨L, a, b, Dle D (by linarith), bH.trans κ1, a1, a2, a3⟩

end Last
