module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Tactic
public import Joined.Hoeffding
public import Joined.LastTools.Slice

@[expose] public section

universe u v w

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

private def drawSum {M k : ℕ} (b : Fin M → ℝ) (a : Fin k → Fin M) : ℝ :=
  ∑ i, b (a i)

private theorem draw_succ_expect {M k : ℕ} (b : Fin M → ℝ) (φ : ℝ → ℝ) :
    (𝔼 a : Fin (k + 1) → Fin M, φ (drawSum b a)) =
      𝔼 y : Fin M, 𝔼 a : Fin k → Fin M, φ (b y + drawSum b a) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin M)
  have h := Fintype.expect_equiv e
    (fun z => φ (b z.1 + drawSum b z.2)) (fun a => φ (drawSum b a)) (fun z => by
      simp [e, drawSum, Fin.sum_univ_succ, Fin.consEquiv_apply])
  rw [← Finset.univ_product_univ, Finset.expect_product] at h
  exact h.symm

private theorem iid_moments {M : ℕ} [Nonempty (Fin M)] (b : Fin M → ℝ)
    (hb : (𝔼 j : Fin M, b j) = 0) (k : ℕ) :
    let μ₂ := 𝔼 j : Fin M, b j ^ 2
    let μ₄ := 𝔼 j : Fin M, b j ^ 4
    (𝔼 a : Fin k → Fin M, drawSum b a) = 0 ∧
    (𝔼 a : Fin k → Fin M, drawSum b a ^ 2) = (k : ℝ) * μ₂ ∧
    (𝔼 a : Fin k → Fin M, drawSum b a ^ 4) =
      (k : ℝ) * μ₄ + 3 * (k : ℝ) * ((k : ℝ) - 1) * μ₂ ^ 2 := by
  dsimp
  induction k with
  | zero => simp [drawSum]
  | succ k ih =>
    let : Nonempty (Fin k → Fin M) := ⟨fun _ => Classical.choice inferInstance⟩
    obtain ⟨ih₁, ih₂, ih₄⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · change (𝔼 a, id (drawSum b a)) = 0
      rw [draw_succ_expect b id]
      simp only [id, expect_add_distrib, Fintype.expect_const, ih₁, add_zero]
      exact hb
    · rw [draw_succ_expect b (fun t => t ^ 2)]
      simp only [show ∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 + (2 * x) * y + y ^ 2 by intros; ring,
        expect_add_distrib, Fintype.expect_const, ← mul_expect, ih₁, ih₂, mul_zero, add_zero,
        Nat.cast_succ]
      ring
    · rw [draw_succ_expect b (fun t => t ^ 4)]
      simp only [show ∀ x y : ℝ, (x + y) ^ 4 =
        x ^ 4 + (4 * x ^ 3) * y + (6 * x ^ 2) * y ^ 2 + 4 * x * y ^ 3 + y ^ 4 by intros; ring,
        expect_add_distrib, Fintype.expect_const, ← mul_expect, ih₁, ih₂, ih₄,
        mul_zero, add_zero, Nat.cast_succ]
      have h₃ : (𝔼 x : Fin M, 4 * b x * (𝔼 a : Fin k → Fin M, drawSum b a ^ 3)) = 0 := by
        rw [← expect_mul, ← mul_expect, hb, mul_zero, zero_mul]
      have h₂ : (𝔼 x : Fin M, 6 * b x ^ 2 * ((k : ℝ) * (𝔼 j : Fin M, b j ^ 2))) =
          6 * (𝔼 j : Fin M, b j ^ 2) * ((k : ℝ) * (𝔼 j : Fin M, b j ^ 2)) := by
        rw [← expect_mul, ← mul_expect]
      rw [h₃, h₂]
      ring

/-- The fourth moment bound in paper 2.2. -/
theorem score_fourth_moment {M k : ℕ} (hk : k ≤ M) (b : Fin M → ℝ)
    (hb : ∑ i, b i = 0) {B : ℝ} (hB : ∀ i, |b i| ≤ B) :
    let V := (k : ℝ) / M * ∑ i, b i ^ 2
    smean (univ : Finset (Fin M)) k (fun X => (∑ i ∈ X, b i) ^ 4) ≤ B ^ 2 * V + 3 * V ^ 2 := by
  dsimp
  by_cases hM : M = 0
  · subst M
    have hk0 : k = 0 := by omega
    subst k
    simp [smean]
  let : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
  let μ₂ := 𝔼 i : Fin M, b i ^ 2
  let μ₄ := 𝔼 i : Fin M, b i ^ 4
  have hmean : (𝔼 i : Fin M, b i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, hb, zero_div]
  have hm := (iid_moments b hmean k).2.2
  change (𝔼 a : Fin k → Fin M, drawSum b a ^ 4) =
    (k : ℝ) * μ₄ + 3 * (k : ℝ) * ((k : ℝ) - 1) * μ₂ ^ 2 at hm
  let φ : (Fin 1 → ℝ) → ℝ := fun v => v 0 ^ 4
  have hφ : ConvexOn ℝ Set.univ φ := by
    let E := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)
    have hpow := (Even.strictConvexOn_pow (n := 4) (by decide) (by decide)).convexOn
    simpa [φ, E, Function.comp_def] using hpow.comp_linearMap E
  have hcmp := convex_sampling M k 1 hk (fun i _ => b i) φ hφ
  simp only [φ] at hcmp
  simp only [Finset.sum_apply] at hcmp
  rw [Window.expectation, Window.expectation, ← expect_eq_sum_div_card,
    ← expect_eq_sum_div_card] at hcmp
  change smean (univ : Finset (Fin M)) k (fun X => (∑ i ∈ X, b i) ^ 4) ≤
    𝔼 a : Fin k → Fin M, drawSum b a ^ 4 at hcmp
  have h4 : μ₄ ≤ B ^ 2 * μ₂ := by
    unfold μ₂ μ₄
    rw [mul_expect]
    apply expect_le_expect
    intro i _
    have hbB : 0 ≤ B := (abs_nonneg _).trans (hB i)
    have hsq : b i ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (b i))]
  have hV : (k : ℝ) * μ₂ = (k : ℝ) / M * ∑ i, b i ^ 2 := by
    unfold μ₂
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    ring
  rw [← hV]
  refine hcmp.trans ?_
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg μ₂)]

end WindowSlices
