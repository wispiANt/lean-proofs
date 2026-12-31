module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite probability inequalities for the presentation step. -/
namespace AlonThree
open Finset

variable {Ω C : Type} [Fintype Ω] [Fintype C]

omit [Fintype Ω] in
/-- Counts c and orderings ω are independent. On every dominating count,
failure at the prescribed presentation forces failure at the sampled count.
The counts need not be independent of one another. -/
theorem count_coupling (p : C → ℝ) (q : Ω → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hq : ∀ ω, 0 ≤ q ω)
    (dom : Finset C) (large : 1 / 2 ≤ ∑ c ∈ dom, p c)
    (fixed : Finset Ω) (failed : C → Finset Ω)
    (mono : ∀ c ∈ dom, fixed ⊆ failed c)
    {ε : ℝ} (small : (∑ c, p c * ∑ ω ∈ failed c, q ω) ≤ ε) :
    (∑ ω ∈ fixed, q ω) ≤ 2 * ε := by
  have h : (1 / 2 : ℝ) * (∑ ω ∈ fixed, q ω) ≤ ε := by
    calc
      _ ≤ (∑ c ∈ dom, p c) * ∑ ω ∈ fixed, q ω :=
        mul_le_mul_of_nonneg_right large (sum_nonneg fun ω _ => hq ω)
      _ = ∑ c ∈ dom, p c * ∑ ω ∈ fixed, q ω := sum_mul _ _ _
      _ ≤ ∑ c ∈ dom, p c * ∑ ω ∈ failed c, q ω := by
        exact sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (mono c hc) fun ω _ _ => hq ω) (hp c)
      _ ≤ ∑ c, p c * ∑ ω ∈ failed c, q ω :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
          mul_nonneg (hp c) (sum_nonneg fun ω _ => hq ω)
      _ ≤ ε := small
  linarith

omit [Fintype C] in
/-- All presentations are tested on the same ordering. No independence
between their failure events is used. -/
theorem menu_bound [DecidableEq Ω] (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (menu : Finset C) (failed : C → Finset Ω) {ε : ℝ}
    (h : ∀ c ∈ menu, (∑ ω ∈ failed c, q ω) ≤ ε) :
    (∑ ω ∈ menu.biUnion failed, q ω) ≤ (menu.card : ℝ) * ε := by
  classical
  calc
    _ ≤ ∑ ω, ∑ c ∈ menu, if ω ∈ failed c then q ω else 0 := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (menu.biUnion failed))
        (fun ω _ _ => sum_nonneg fun _ _ => by split <;> simp [hq]))
      apply sum_le_sum
      intro ω hω
      obtain ⟨c, hc, hf⟩ := mem_biUnion.mp hω
      exact le_trans (by rw [ite_eq_left hf]) (single_le_sum
        (f := fun i => if ω ∈ failed i then q ω else 0)
        (fun _ _ => by split <;> simp [hq]) hc)
    _ = ∑ c ∈ menu, ∑ ω ∈ failed c, q ω := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _c ∈ menu, ε := sum_le_sum h
    _ = _ := by simp

/-- Fix a deterministic layout after averaging over layouts. -/
theorem fix_layout [Nonempty Ω] (w f : Ω → ℝ) (hw : ∀ i, 0 < w i)
    (total : ∑ i, w i = 1) {ε : ℝ} (h : (∑ i, w i * f i) ≤ ε) :
    ∃ i, f i ≤ ε := by
  by_contra! hn
  have lt : (∑ i, w i * ε) < ∑ i, w i * f i :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => mul_lt_mul_of_pos_left (hn i) (hw i)
  rw [← sum_mul, total, one_mul] at lt
  exact lt.not_ge h

end AlonThree
