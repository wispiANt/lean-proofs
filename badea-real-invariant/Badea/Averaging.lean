module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Recursive averaging after Badea, arXiv:2612.11974v1, Lemma 2.3(a).
Quadratic penalties for distance from each anchor avoid path enumeration. -/

open scoped InnerProductSpace
namespace Badea

/-- Endpoint projections scaled by √2, so each retracts the inclusion. -/
structure EndSplit (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  incl : E →ₗᵢ[ℝ] F
  left : F →L[ℝ] E
  right : F →L[ℝ] E
  left_incl : ∀ x, left (incl x) = x
  right_incl : ∀ x, right (incl x) = x
  energy : ∀ v, ‖left v‖ ^ 2 + ‖right v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2

namespace EndSplit
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : EndSplit E F)

def Places (I : Set (E →L[ℝ] E)) (J : Set (F →L[ℝ] F)) (δ : ℝ) : Prop :=
  ∀ A ∈ I, ∀ B ∈ I, ∃ D ∈ J, ∀ v w : F,
    (⟪A (s.left v), s.left w⟫_ℝ + ⟪B (s.right v), s.right w⟫_ℝ) / 2 -
      δ * ‖v‖ * ‖w‖ ≤ ⟪D v, w⟫_ℝ

theorem places_of_norm {I : Set (E →L[ℝ] E)} {J : Set (F →L[ℝ] F)} {δ : ℝ}
    (h : ∀ A ∈ I, ∀ B ∈ I, ∃ D ∈ J, ∃ P : F →L[ℝ] F, ‖D - P‖ ≤ δ ∧
      ∀ v w, ⟪P v, w⟫_ℝ =
        (⟪A (s.left v), s.left w⟫_ℝ + ⟪B (s.right v), s.right w⟫_ℝ) / 2) :
    s.Places I J δ := by
  intro A hA B hB
  obtain ⟨D,hD,P,hd,hp⟩ := h A hA B hB
  refine ⟨D,hD,fun v w => ?_⟩
  have he := (real_inner_le_norm ((P - D) v) w).trans
    (mul_le_mul_of_nonneg_right (((P - D).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev P D).le.trans hd) (norm_nonneg _)))
      (norm_nonneg _))
  rw [sub_apply, inner_sub_left, hp] at he
  linarith

theorem prod_bound (v w : F) :
    ‖s.left v‖ * ‖s.left w‖ + ‖s.right v‖ * ‖s.right w‖ ≤ 2 * ‖v‖ * ‖w‖ := by
  have h := mul_le_mul (s.energy v) (s.energy w) (by positivity) (by positivity)
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  linarith only [h, sq_nonneg (‖s.left v‖ * ‖s.right w‖ - ‖s.right v‖ * ‖s.left w‖)]

theorem energy_sub (v : F) (a : E) :
    ‖s.left v - a‖ ^ 2 + ‖s.right v - a‖ ^ 2 ≤ 2 * ‖v - s.incl a‖ ^ 2 := by
  simpa only [map_sub, s.left_incl, s.right_incl] using s.energy (v - s.incl a)

end EndSplit

private theorem penalty_base {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Set (E →L[ℝ] E)) (a b : E) (μ : ℝ) (hμ : 0 ≤ μ) (hzero : 0 ∈ I)
    (hbase : ∀ v w : E, ‖v - a‖ ≤ 1/4 → ‖w - b‖ ≤ 1/4 → ∃ A ∈ I, μ ≤ ⟪A v,w⟫_ℝ)
    (v w : E) :
    ∃ A ∈ I, μ * (1 - 16 * (‖v - a‖ ^ 2 + ‖w - b‖ ^ 2)) ≤ ⟪A v, w⟫_ℝ := by
  by_cases h : ‖v - a‖ ^ 2 + ‖w - b‖ ^ 2 < 1/16
  · obtain ⟨A,hA,hp⟩ := hbase v w (by nlinarith [sq_nonneg ‖w - b‖])
      (by nlinarith [sq_nonneg ‖v - a‖])
    exact ⟨A,hA, le_trans (mul_le_of_le_one_right hμ (by
      linarith [sq_nonneg ‖v - a‖, sq_nonneg ‖w - b‖])) hp⟩
  · refine ⟨0,hzero,?_⟩
    rw [zero_apply, inner_zero_left]
    exact mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

/-- The loss accumulates once per level, independently of the number of copies.
Here δ j is the loss for the step from j to j+1. -/
theorem averaging (s : ∀ n, EndSplit (E n) (E (n+1)))
    (I : ∀ n, Set (E n →L[ℝ] E n)) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hp : ∀ j, (s j).Places (I j) (I (j+1)) (δ j))
    (a b : ∀ n, E n) {n : ℕ}
    (ha : ∀ j ≥ n, (s j).incl (a j) = a (j+1))
    (hb : ∀ j ≥ n, (s j).incl (b j) = b (j+1))
    (μ : ℝ) (hμ : 0 ≤ μ) (hzero : 0 ∈ I n)
    (hbase : ∀ v w : E n, ‖v - a n‖ ≤ 1/4 → ‖w - b n‖ ≤ 1/4 →
      ∃ A ∈ I n, μ ≤ ⟪A v,w⟫_ℝ) :
    ∀ N ≥ n, ∀ v w : E N, ∃ A ∈ I N,
      μ * (1 - 16 * (‖v - a N‖ ^ 2 + ‖w - b N‖ ^ 2)) -
        (∑ j ∈ Finset.Ico n N, δ j) * ‖v‖ * ‖w‖ ≤ ⟪A v,w⟫_ℝ := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro v w
    simpa using penalty_base (I n) (a n) (b n) μ hμ hzero hbase v w
  | succ N hN ih =>
    intro v w
    obtain ⟨A,hA,hv⟩ := ih ((s N).left v) ((s N).left w)
    obtain ⟨B,hB,hw⟩ := ih ((s N).right v) ((s N).right w)
    obtain ⟨D,hD,hpair⟩ := hp N A hA B hB
    refine ⟨D,hD,le_trans ?_ (hpair v w)⟩
    have hx := (s N).energy_sub v (a N)
    have hy := (s N).energy_sub w (b N)
    rw [ha N hN] at hx
    rw [hb N hN] at hy
    have hs : 0 ≤ ∑ j ∈ Finset.Ico n N, δ j := Finset.sum_nonneg (fun j _ => hδ j)
    rw [Finset.sum_Ico_succ_top hN]
    linarith only [hv, hw, mul_le_mul_of_nonneg_left hx hμ, mul_le_mul_of_nonneg_left hy hμ,
      mul_le_mul_of_nonneg_left ((s N).prod_bound v w) hs]

end Badea
