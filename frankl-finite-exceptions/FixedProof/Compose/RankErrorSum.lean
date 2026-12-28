module

public import FixedProof.Scores.L39D
public import FixedProof.Scores.Split43a

@[expose] public section

open Finset
open scoped BigOperators

namespace Last.Sc

variable {α : Type*} [DecidableEq α] {U V : Finset α}
variable {r : ℕ} {B L κ e R : ℤ} {p₁ : ℝ}
variable {f : ℤ → Finset α → Finset α → Prop}

/-- Separate the score bound and the local share discrepancy in the root
mean square error of the partner approximation. -/
theorem E42_sqrt_le {a B₁ B₂ B₃ ε Q : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    √(E42 a B₁ B₂ B₃ ε Q) ≤
      3 * √Q * ((68 * B₂ + 8 * B₃) * a + 6 * (B₁ + B₂) * ε) := by
  let q := √Q
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ 1 := Real.sqrt_le_one.mpr hQ1
  have sq : q ^ 2 = Q := Real.sq_sqrt hQ
  have le_q : Q ≤ q := by rw [← sq, pow_two]; exact mul_le_of_le_one_left q0 q1
  let x₁ := a * (64 * B₂ * q + 8 * B₃ * q)
  let x₂ := B₁ * (6 * ε) * q
  let x₃ := 4 * B₂ * a * q
  let x₄ := B₂ * (6 * ε) * q
  have n₁ : 0 ≤ x₁ := by dsimp [x₁]; positivity
  have n₂ : 0 ≤ x₂ := by dsimp [x₂]; positivity
  have n₃ : 0 ≤ x₃ := by dsimp [x₃]; positivity
  have n₄ : 0 ≤ x₄ := by dsimp [x₄]; positivity
  have hA : a * (64 * B₂ * q + 8 * B₃ * Q) ≤ x₁ := by dsimp [x₁]; gcongr
  have hB : B₂ * (6 * ε) * Q ≤ x₄ := by dsimp [x₄]; gcongr
  have b₁ := pow_le_pow_left₀
    (show 0 ≤ a * (64 * B₂ * q + 8 * B₃ * Q) by positivity) hA 2
  have b₂ : B₁ ^ 2 * (6 * ε) ^ 2 * Q = x₂ ^ 2 := by
    rw [← sq]
    dsimp [x₂]
    ring
  have b₃ : B₂ ^ 2 * (1 + 3 * 3) * a ^ 2 * Q ≤ x₃ ^ 2 := by
    rw [← sq]
    dsimp [x₃]
    nlinarith only [show 0 ≤ (B₂ * a * q) ^ 2 by positivity]
  have b₄ := pow_le_pow_left₀ (show 0 ≤ B₂ * (6 * ε) * Q by positivity) hB 2
  have b₄' : B₂ ^ 2 * (6 * ε) ^ 2 * Q ^ 2 ≤ x₄ ^ 2 := by
    simpa only [mul_pow] using b₄
  have b : E42 a B₁ B₂ B₃ ε Q ≤ 8 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
    change 8 * ((a * (64 * B₂ * q + 8 * B₃ * Q)) ^ 2 + B₁ ^ 2 * (6 * ε) ^ 2 * Q +
      B₂ ^ 2 * (1 + 3 * 3) * a ^ 2 * Q + B₂ ^ 2 * (6 * ε) ^ 2 * Q ^ 2) ≤ _
    gcongr
    exact b₂.le
  have c : 8 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) ≤
      (3 * (x₁ + x₂ + x₃ + x₄)) ^ 2 := by
    nlinarith only [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃, sq_nonneg x₄,
      mul_nonneg n₁ n₂, mul_nonneg n₁ n₃, mul_nonneg n₁ n₄,
      mul_nonneg n₂ n₃, mul_nonneg n₂ n₄, mul_nonneg n₃ n₄]
  calc
    _ ≤ 3 * (x₁ + x₂ + x₃ + x₄) := (Real.sqrt_le_iff.mpr ⟨by positivity, b.trans c⟩)
    _ = _ := by change _ = 3 * q * _; dsimp [x₁, x₂, x₃, x₄]; ring

/-- A linear rank-dependence of the normal-approximation error only costs the
first weighted moment of the erroneous layers. -/
theorem rank_error_sum (h : Nest V B L f)
    (hn : Num r U.card V.card B L κ e p₁ R) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    {δ : ℤ → ℝ} {C₀ C₁ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hδ : ∀ j ∈ Ioc (-B) L, δ j ≤ C₀ + C₁ * (1 + |(j : ℝ)|)) :
    ∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * δ j ≤
      32 * D * C₀ + 64 * D ^ 2 * C₁ := by
  calc
    _ ≤ ∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * (C₀ + C₁ * (1 + |(j : ℝ)|)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hδ j hj) (Real.sqrt_nonneg _)
    _ = C₀ * (∑ j ∈ Ioc (-B) L, (1 + |(j : ℝ)|) ^ 0 * √(err U V f κ e j)) +
        C₁ * (∑ j ∈ Ioc (-B) L, (1 + |(j : ℝ)|) ^ 1 * √(err U V f κ e j)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ C₀ * ((2 * D) ^ 0 * (32 * D)) + C₁ * ((2 * D) ^ 1 * (32 * D)) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_layers h hn.room hD1 hD (by decide)) h₀)
        (mul_le_mul_of_nonneg_left (sum_layers h hn.room hD1 hD (by decide)) h₁)
    _ = _ := by ring

/-- The partner approximation summed over the erroneous layers, when the share
discrepancy grows linearly with the distance from rank zero. -/
theorem normal_rank_error_sum (h : Nest V B L f)
    (hn : Num r U.card V.card B L κ e p₁ R) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    {a B₁ B₂ B₃ Q C₀ C₁ : ℝ} (ha : 0 ≤ a)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (h₀ : 0 ≤ C₀) (h₁' : 0 ≤ C₁) {ε : ℤ → ℝ}
    (hε : ∀ j ∈ Ioc (-B) L, 0 ≤ ε j ∧ ε j ≤ C₀ + C₁ * (1 + |(j : ℝ)|)) :
    ∑ j ∈ Ioc (-B) L, √(err U V f κ e j) * √(E42 a B₁ B₂ B₃ (ε j) Q) ≤
      3 * √Q * (32 * D * ((68 * B₂ + 8 * B₃) * a + 6 * (B₁ + B₂) * C₀) +
        64 * D ^ 2 * (6 * (B₁ + B₂) * C₁)) := by
  let c₀ := 3 * √Q * ((68 * B₂ + 8 * B₃) * a + 6 * (B₁ + B₂) * C₀)
  let c₁ := 3 * √Q * (6 * (B₁ + B₂) * C₁)
  have hδ (j : ℤ) (hj : j ∈ Ioc (-B) L) : √(E42 a B₁ B₂ B₃ (ε j) Q) ≤ c₀ + c₁ * (1 + |(j : ℝ)|) := by
    obtain ⟨ε0, ε1⟩ := hε j hj
    calc
      _ ≤ 3 * √Q * ((68 * B₂ + 8 * B₃) * a +
          6 * (B₁ + B₂) * (C₀ + C₁ * (1 + |(j : ℝ)|))) := by
        refine (E42_sqrt_le ha h₁ h₂ h₃ ε0 hQ hQ1).trans ?_
        gcongr
      _ = _ := by dsimp [c₀, c₁]; ring
  exact (rank_error_sum h hn hD1 hD (C₀ := c₀) (C₁ := c₁)
    (by dsimp [c₀]; positivity) (by dsimp [c₁]; positivity) hδ).trans_eq
      (by dsimp [c₀, c₁]; ring)

end Last.Sc
